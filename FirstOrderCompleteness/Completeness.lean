/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FirstOrderCompleteness.Henkin
public import FirstOrderCompleteness.Soundness

/-!
# Gödel's completeness theorem

What is true in all models of a theory is derivable from it. The language can have any cardinality.
Truth in all models is Mathlib's `T ⊨ᵇ φ`, and satisfiability is Mathlib's `T.IsSatisfiable`.

* `exists_model`: a consistent set of formulas has a model, with a bound for its cardinality.
* `derives_iff`: completeness for derivations with assumptions.
* `provable_iff_models`: `T ⊢ᵇ φ ↔ T ⊨ᵇ φ`.
* `consistent_iff_isSatisfiable`: a theory is consistent iff it is satisfiable.
* `isComplete_iff`: Mathlib's `T.IsComplete` in terms of derivations.
* `isSatisfiable_iff_isFinitelySatisfiable`, `models_iff_exists_finset`: the compactness theorem. It
  follows from the finiteness of derivations. No ultraproducts are used.
* `exists_model_card_le`: a satisfiable theory has a model whose cardinality is at most that of the
  language or `ℵ₀`.

## References

* K. Gödel, *Die Vollständigkeit der Axiome des logischen Funktionenkalküls*, Monatshefte für
  Mathematik und Physik 37 (1930)
* L. Henkin, *The completeness of the first-order functional calculus*, Journal of Symbolic Logic 14
  (1949)
-/

@[expose] public section

universe u v w

namespace FirstOrderCompleteness

open FirstOrder FirstOrder.Language Set Cardinal

variable {L : Language.{u, v}} {α : Type w} {n : ℕ} {T : L.Theory}

/-! ### The theorem -/

/-- **Model existence**: if falsity is not derivable from `T` and `Γ`, then there is a model of `T`
with an assignment that makes all formulas in `Γ` true. The cardinality of the model is at
most the largest of `ℵ₀`, the number of variables and the number of symbols. -/
theorem exists_model {Γ : Set (L.BoundedFormula α n)} (h : ¬ Derives T Γ ⊥) :
    ∃ (M : Theory.ModelType.{u, v, max u v w} T) (v : α → M) (xs : Fin n → M),
      (∀ φ ∈ Γ, φ.Realize v xs) ∧ #M ≤ formulaCard L α := by
  obtain ⟨Δ, hΔ, hΓ⟩ := exists_isHenkin h
  have := hΔ.model
  have := hΔ.nonempty
  refine ⟨⟨hΔ.TermModel⟩, fun a => .mk hΔ (var (.inl (.inl (.inl a)))),
    fun i => .mk hΔ (var (.inl (.inl (.inr i)))), fun φ hφ => ?_, ?_⟩
  · have := (hΔ.realize_iff_sub (sub φ old) var).2 (by rw [sub_var]; exact hΓ φ hφ)
    rw [realize_sub] at this
    exact this
  · refine mk_quotient_le.trans (Term.card_le.trans (max_le (le_max_left ..) ?_))
    have h₀ : ℵ₀ ≤ formulaCard L α := le_max_left ..
    have hF : Cardinal.lift.{v} #(Σ i, L.Functions i) ≤ L.card := by
      rw [Language.card, Language.Symbols, mk_sum]
      exact self_le_add_right ..
    rw [mk_sum, mk_sum, lift_add]
    refine add_le_of_le h₀ (add_le_of_le h₀ ?_ (by simp)) ?_
    · rw [Cardinal.lift_lift, Cardinal.lift_id'.{u, max u v w}]
      exact mk_witnessVar_le
    · refine le_trans (le_of_eq ?_) ((Cardinal.lift_le.{w}.2 hF).trans
        ((le_max_right ..).trans (le_max_right ..)))
      rw [Cardinal.lift_lift]
      exact congrFun Cardinal.lift_umax _

/-- **Completeness**, for derivations with assumptions: a formula is derivable from `T` and `Γ` iff
it is true in every model of `T` under every assignment that makes `Γ` true. -/
theorem derives_iff {Γ : Set (L.BoundedFormula α n)} {φ : L.BoundedFormula α n} :
    Derives T Γ φ ↔ ∀ (M : Theory.ModelType.{u, v, max u v w} T) (v : α → M) (xs : Fin n → M),
      (∀ ψ ∈ Γ, ψ.Realize v xs) → φ.Realize v xs := by
  refine ⟨fun h M v xs => h.sound M v xs, fun h => .raa ?_⟩
  by_contra hc
  obtain ⟨M, v, xs, hM, -⟩ := exists_model hc
  exact hM _ (mem_insert ..) (h M v xs fun ψ hψ => hM ψ (mem_insert_of_mem _ hψ))

/-- **Gödel's completeness theorem**, with soundness: a formula is derivable from a theory iff it is
true in all models of the theory. -/
theorem provable_iff_models {φ : L.BoundedFormula α n} : T ⊢ᵇ φ ↔ T ⊨ᵇ φ :=
  derives_iff.trans (forall_congr' fun _ => by simp)

/-- **A theory is consistent iff it is satisfiable.** -/
theorem consistent_iff_isSatisfiable : Consistent T ↔ T.IsSatisfiable := by
  refine ⟨fun h => ?_, fun ⟨M⟩ => consistent_of_model T M⟩
  obtain ⟨M, -⟩ := exists_model h
  exact ⟨M⟩

/-- A theory is complete iff it is consistent and proves every sentence or its negation. -/
theorem isComplete_iff :
    T.IsComplete ↔ Consistent T ∧ ∀ φ : L.Sentence, T ⊢ᵇ φ ∨ T ⊢ᵇ φ.not := by
  simp only [Theory.IsComplete, consistent_iff_isSatisfiable, provable_iff_models]

/-- The sentences provable from a complete theory are those that are true in any one model. -/
theorem provable_iff_realize (hT : T.IsComplete) (M : Type*) [L.Structure M] [M ⊨ T] [Nonempty M]
    {φ : L.Sentence} : T ⊢ᵇ φ ↔ M ⊨ φ := by
  rw [provable_iff_models, hT.realize_sentence_iff]

/-! ### Compactness -/

/-- **The compactness theorem.** The proof goes through derivations. -/
theorem isSatisfiable_iff_isFinitelySatisfiable :
    T.IsSatisfiable ↔ T.IsFinitelySatisfiable := by
  rw [← consistent_iff_isSatisfiable, consistent_iff_finite]
  refine ⟨fun h T₀ hT => consistent_iff_isSatisfiable.1 (h _ hT T₀.finite_toSet),
    fun h T₀ hT fT => consistent_iff_isSatisfiable.2 ?_⟩
  have := h fT.toFinset (by simpa using hT)
  rwa [fT.coe_toFinset] at this

/-- **A consequence of a theory follows from finitely many axioms**, for formulas with free
variables. -/
theorem models_iff_exists_finset {φ : L.BoundedFormula α n} :
    T ⊨ᵇ φ ↔ ∃ T₀ : Finset L.Sentence, (T₀ : L.Theory) ⊆ T ∧ (T₀ : L.Theory) ⊨ᵇ φ := by
  simp only [← provable_iff_models]
  refine ⟨fun h => ?_, fun ⟨T₀, hT, h⟩ => h.mono hT⟩
  obtain ⟨T₀, hT, fT, h⟩ := h.exists_finite
  exact ⟨fT.toFinset, by simpa using hT, by simpa using h⟩

/-! ### The size of models -/

/-- A satisfiable theory has a model with at most `max ℵ₀ L.card` elements. -/
theorem exists_model_card_le (hT : T.IsSatisfiable) :
    ∃ M : Theory.ModelType.{u, v, max u v} T, #M ≤ max ℵ₀ L.card := by
  obtain ⟨M, -, -, -, h⟩ := exists_model (consistent_iff_isSatisfiable.2 hT)
  exact ⟨M, by simpa using h⟩

end FirstOrderCompleteness
