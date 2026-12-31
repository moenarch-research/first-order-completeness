/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FirstOrderCompleteness.Substitution
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Tauto

/-!
# Natural deduction for Mathlib's first-order formulas

`Derives T Γ φ` says that the formula `φ` can be derived from the axioms in the theory `T` and the
assumptions in `Γ`. The formulas in `Γ` and `φ` share a context: free variables in `α` and `n` bound
variables in scope. The rules are those of natural deduction for falsity, implication, the universal
quantifier and equality, in classical logic. Mathlib defines the other connectives by these.

The structures of model theory are not empty. A calculus must take account of this if a context may
have no variables and the language no constants. The rule `Derives.fresh` does it: a variable that
does not occur in the assumptions or in the conclusion may be dropped from the context.

* `Derives`: the calculus.
* `Derives.weaken`, `Derives.exists_finite`: more assumptions do no harm, and finitely many are
  enough.
* `Derives.sub`: derivations are closed under substitution of terms for variables.
* `Derives.cut`, `derives_insert_iff`: the cut rule and the deduction theorem for assumptions.
* `derives_insert_theory_iff`: the deduction theorem for axioms.
* `derives_all_iff`, `provable_alls_iff`: generalisation.
* `Derives.eq_symm`, `Derives.eq_trans`, `Derives.eq_func`, `Derives.rewrite`: equality. The rules
  are reflexivity and Leibniz's law. Symmetry, transitivity and replacement, which are rules in van
  Dalen's book, are derived.
* `Provable T φ`, written `T ⊢ᵇ φ`: derivability without assumptions.
* `Consistent T`: falsity is not derivable from `T`.

## References

* D. van Dalen, *Logic and Structure*, 5th edition, Springer, 2013
-/

@[expose] public section

universe u v w w'

namespace FirstOrderCompleteness

open FirstOrder FirstOrder.Language Set

variable {L : Language.{u, v}} {α : Type w} {β : Type w'} {n m : ℕ}

/-- `Derives T Γ φ`: there is a derivation of `φ` from axioms in `T` and assumptions in `Γ`, by the
rules of natural deduction for classical logic with equality. -/
inductive Derives (T : L.Theory) :
    ∀ {n : ℕ}, Set (L.BoundedFormula α n) → L.BoundedFormula α n → Prop
  /-- An axiom of the theory. -/
  | ax {n : ℕ} {Γ : Set (L.BoundedFormula α n)} {ψ : L.Sentence} (h : ψ ∈ T) :
      Derives T Γ (embed ψ)
  /-- An assumption. -/
  | hyp {n : ℕ} {Γ : Set (L.BoundedFormula α n)} {φ : L.BoundedFormula α n} (h : φ ∈ Γ) :
      Derives T Γ φ
  /-- Introduction of an implication. -/
  | impI {n : ℕ} {Γ : Set (L.BoundedFormula α n)} {φ ψ : L.BoundedFormula α n}
      (h : Derives T (insert φ Γ) ψ) : Derives T Γ (φ.imp ψ)
  /-- Modus ponens. -/
  | impE {n : ℕ} {Γ : Set (L.BoundedFormula α n)} {φ ψ : L.BoundedFormula α n}
      (h : Derives T Γ (φ.imp ψ)) (h' : Derives T Γ φ) : Derives T Γ ψ
  /-- Proof by contradiction. -/
  | raa {n : ℕ} {Γ : Set (L.BoundedFormula α n)} {φ : L.BoundedFormula α n}
      (h : Derives T (insert φ.not Γ) ⊥) : Derives T Γ φ
  /-- Generalisation. The new variable does not occur in the assumptions. -/
  | allI {n : ℕ} {Γ : Set (L.BoundedFormula α n)} {φ : L.BoundedFormula α (n + 1)}
      (h : Derives T (lift '' Γ) φ) : Derives T Γ φ.all
  /-- Instantiation. -/
  | allE {n : ℕ} {Γ : Set (L.BoundedFormula α n)} {φ : L.BoundedFormula α (n + 1)}
      (h : Derives T Γ φ.all) (t : L.Term (α ⊕ Fin n)) : Derives T Γ (inst φ t)
  /-- Everything is equal to itself. -/
  | eqI {n : ℕ} {Γ : Set (L.BoundedFormula α n)} (t : L.Term (α ⊕ Fin n)) :
      Derives T Γ (t.bdEqual t)
  /-- Leibniz's law. -/
  | eqE {n : ℕ} {Γ : Set (L.BoundedFormula α n)} {s t : L.Term (α ⊕ Fin n)}
      (φ : L.BoundedFormula α (n + 1)) (h : Derives T Γ (s.bdEqual t))
      (h' : Derives T Γ (inst φ s)) : Derives T Γ (inst φ t)
  /-- A variable that does not occur can be dropped, because there is something. -/
  | fresh {n : ℕ} {Γ : Set (L.BoundedFormula α n)} {φ : L.BoundedFormula α n}
      (h : Derives T (lift '' Γ) (lift φ)) : Derives T Γ φ

namespace Derives

variable {T T' : L.Theory} {Γ Γ' : Set (L.BoundedFormula α n)} {φ ψ χ : L.BoundedFormula α n}

/-! ### Structural properties -/

/-- More axioms and more assumptions do no harm. -/
theorem weaken (h : Derives T Γ φ) (hT : T ⊆ T') (hΓ : Γ ⊆ Γ') : Derives T' Γ' φ := by
  induction h with
  | ax h => exact ax (hT h)
  | hyp h => exact hyp (hΓ h)
  | impI _ ih => exact impI (ih (insert_subset_insert hΓ))
  | impE _ _ ih ih' => exact impE (ih hΓ) (ih' hΓ)
  | raa _ ih => exact raa (ih (insert_subset_insert hΓ))
  | allI _ ih => exact allI (ih (image_mono hΓ))
  | allE _ t ih => exact allE (ih hΓ) t
  | eqI t => exact eqI t
  | eqE φ _ _ ih ih' => exact eqE φ (ih hΓ) (ih' hΓ)
  | fresh _ ih => exact fresh (ih (image_mono hΓ))

/-- What can be derived from some assumptions can be derived from more. -/
theorem mono (h : Derives T Γ φ) (hΓ : Γ ⊆ Γ') : Derives T Γ' φ :=
  h.weaken Subset.rfl hΓ

private theorem finite_insert {T : L.Theory} {Γ : Set (L.BoundedFormula α n)}
    {φ ψ : L.BoundedFormula α n}
    (h : ∃ T₀ ⊆ T, ∃ Γ₀ ⊆ insert φ Γ, T₀.Finite ∧ Γ₀.Finite ∧ Derives T₀ Γ₀ ψ) :
    ∃ T₀ ⊆ T, ∃ Γ₀ ⊆ Γ, T₀.Finite ∧ Γ₀.Finite ∧ Derives T₀ (insert φ Γ₀) ψ := by
  obtain ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, h⟩ := h
  refine ⟨T₀, hT, Γ₀ \ {φ}, ?_, fT, fΓ.sdiff, h.mono ?_⟩
  · exact fun ψ hψ => (hΓ hψ.1).resolve_left hψ.2
  · exact fun ψ hψ => or_iff_not_imp_left.2 fun h => ⟨hψ, h⟩

private theorem finite_image {T : L.Theory} {Γ : Set (L.BoundedFormula α n)}
    {ψ : L.BoundedFormula α (n + 1)}
    (h : ∃ T₀ ⊆ T, ∃ Γ₀ ⊆ lift '' Γ, T₀.Finite ∧ Γ₀.Finite ∧ Derives T₀ Γ₀ ψ) :
    ∃ T₀ ⊆ T, ∃ Γ₀ ⊆ Γ, T₀.Finite ∧ Γ₀.Finite ∧ Derives T₀ (lift '' Γ₀) ψ := by
  obtain ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, h⟩ := h
  obtain ⟨Γ₁, h₁, f₁, rfl⟩ := exists_subset_image_finite_and.1 ⟨Γ₀, hΓ, fΓ, rfl⟩
  exact ⟨T₀, hT, Γ₁, h₁, fT, f₁, h⟩

/-- **A derivation uses finitely many axioms and finitely many assumptions.** -/
theorem exists_finite (h : Derives T Γ φ) :
    ∃ T₀ ⊆ T, ∃ Γ₀ ⊆ Γ, T₀.Finite ∧ Γ₀.Finite ∧ Derives T₀ Γ₀ φ := by
  induction h with
  | @ax _ _ ψ h =>
    exact ⟨{ψ}, by simpa, ∅, empty_subset _, finite_singleton _, finite_empty, ax rfl⟩
  | @hyp _ _ φ h =>
    exact ⟨∅, empty_subset _, {φ}, by simpa, finite_empty, finite_singleton _, hyp rfl⟩
  | impI _ ih =>
    obtain ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, h⟩ := finite_insert ih
    exact ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, impI h⟩
  | impE _ _ ih ih' =>
    obtain ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, h⟩ := ih
    obtain ⟨T₁, hT', Γ₁, hΓ', fT', fΓ', h'⟩ := ih'
    exact ⟨T₀ ∪ T₁, union_subset hT hT', Γ₀ ∪ Γ₁, union_subset hΓ hΓ', fT.union fT', fΓ.union fΓ',
      impE (h.weaken subset_union_left subset_union_left)
        (h'.weaken subset_union_right subset_union_right)⟩
  | raa _ ih =>
    obtain ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, h⟩ := finite_insert ih
    exact ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, raa h⟩
  | allI _ ih =>
    obtain ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, h⟩ := finite_image ih
    exact ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, allI h⟩
  | allE _ t ih =>
    obtain ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, h⟩ := ih
    exact ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, allE h t⟩
  | eqI t => exact ⟨∅, empty_subset _, ∅, empty_subset _, finite_empty, finite_empty, eqI t⟩
  | eqE φ _ _ ih ih' =>
    obtain ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, h⟩ := ih
    obtain ⟨T₁, hT', Γ₁, hΓ', fT', fΓ', h'⟩ := ih'
    exact ⟨T₀ ∪ T₁, union_subset hT hT', Γ₀ ∪ Γ₁, union_subset hΓ hΓ', fT.union fT', fΓ.union fΓ',
      eqE φ (h.weaken subset_union_left subset_union_left)
        (h'.weaken subset_union_right subset_union_right)⟩
  | fresh _ ih =>
    obtain ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, h⟩ := finite_image ih
    exact ⟨T₀, hT, Γ₀, hΓ, fT, fΓ, fresh h⟩

theorem image_lift_sub (Γ : Set (L.BoundedFormula α n)) (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) :
    (fun φ => FirstOrderCompleteness.sub φ (up σ)) '' (lift '' Γ) =
      lift '' ((fun φ => FirstOrderCompleteness.sub φ σ) '' Γ) := by
  simp only [image_image, lift_sub]

/-- **Derivations are closed under substitution.** Terms can be put for the free variables and for
the bound variables in scope, in the assumptions and in the conclusion. -/
theorem sub (h : Derives T Γ φ) (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) :
    Derives T ((fun φ => FirstOrderCompleteness.sub φ σ) '' Γ)
      (FirstOrderCompleteness.sub φ σ) := by
  induction h generalizing m with
  | ax h => rw [embed_sub]; exact ax h
  | hyp h => exact hyp (mem_image_of_mem _ h)
  | impI _ ih => exact impI (by simpa only [image_insert_eq] using ih σ)
  | impE _ _ ih ih' => exact impE (ih σ) (ih' σ)
  | raa _ ih => exact raa (by simpa only [image_insert_eq, sub_not, sub_bot] using ih σ)
  | allI _ ih => exact allI (by simpa only [image_lift_sub] using ih (up σ))
  | allE _ t ih => rw [inst_sub]; exact allE (ih σ) _
  | eqI t => exact eqI _
  | eqE φ _ _ ih ih' =>
    rw [inst_sub]
    exact eqE _ (ih σ) (by simpa only [inst_sub] using ih' σ)
  | fresh _ ih => exact fresh (by simpa only [image_lift_sub, ← lift_sub] using ih (up σ))

/-- A formula that is derivable stays so with one more variable in scope. -/
theorem lift (h : Derives T Γ φ) :
    Derives T (FirstOrderCompleteness.lift '' Γ) (FirstOrderCompleteness.lift φ) :=
  h.sub _

/-- **The deduction theorem.** -/
theorem _root_.FirstOrderCompleteness.derives_insert_iff :
    Derives T (insert φ Γ) ψ ↔ Derives T Γ (φ.imp ψ) :=
  ⟨impI, fun h => impE (h.mono (subset_insert ..)) (hyp (mem_insert ..))⟩

/-- **The cut rule.** -/
theorem cut (h : Derives T Γ φ) (h' : Derives T (insert φ Γ) ψ) : Derives T Γ ψ :=
  impE (impI h') h

/-- All assumptions can be replaced by derivations. -/
theorem cut_all (h : Derives T Γ φ) (hΓ : ∀ ψ ∈ Γ, Derives T Γ' ψ) : Derives T Γ' φ := by
  obtain ⟨T₀, hT, Γ₀, h₀, -, fΓ, h₁⟩ := h.exists_finite
  replace h : Derives T (Γ₀ ∪ Γ') φ := h₁.weaken hT subset_union_left
  clear hT h₁
  induction Γ₀, fΓ using Set.Finite.induction_on generalizing φ with
  | empty => simpa using h
  | @insert ψ Γ₀ _ _ ih =>
    rw [insert_union] at h
    exact impE (ih ((subset_insert ..).trans h₀) (impI h)) (hΓ ψ (h₀ (mem_insert ..)))

/-! ### Propositional rules -/

/-- From a contradiction everything can be derived. -/
theorem botE (h : Derives T Γ ⊥) : Derives T Γ φ := raa (h.mono (subset_insert ..))

/-- To derive `¬φ`, derive a contradiction from `φ`. -/
theorem notI (h : Derives T (insert φ Γ) ⊥) : Derives T Γ φ.not := impI h

/-- From `¬φ` and `φ` everything can be derived. -/
theorem notE (h : Derives T Γ φ.not) (h' : Derives T Γ φ) : Derives T Γ ψ := botE (impE h h')

/-- From `¬¬φ` one can derive `φ`. -/
theorem not_not (h : Derives T Γ φ.not.not) : Derives T Γ φ :=
  raa (impE (h.mono (subset_insert ..)) (hyp (mem_insert ..)))

/-- The excluded middle as a rule. -/
theorem byCases (h : Derives T (insert φ Γ) ψ) (h' : Derives T (insert φ.not Γ) ψ) :
    Derives T Γ ψ := by
  refine raa ?_
  have h₁ : Derives T (insert ψ.not Γ) φ.not := notI <|
    impE (hyp (mem_insert_of_mem _ (mem_insert ..)))
      (h.mono (insert_subset_insert (subset_insert ..)))
  exact cut h₁ (impE (hyp (mem_insert_of_mem _ (mem_insert ..)))
    (h'.mono (insert_subset_insert (subset_insert ..))))

/-- A conjunction can be derived from its two parts. -/
theorem andI (h : Derives T Γ φ) (h' : Derives T Γ ψ) : Derives T Γ (φ ⊓ ψ) :=
  notI (impE (impE (hyp (mem_insert ..)) (h.mono (subset_insert ..))) (h'.mono (subset_insert ..)))

theorem andE₁ (h : Derives T Γ (φ ⊓ ψ)) : Derives T Γ φ :=
  raa (impE (h.mono (subset_insert ..))
    (impI (notE (hyp (mem_insert_of_mem _ (mem_insert ..))) (hyp (mem_insert ..)))))

theorem andE₂ (h : Derives T Γ (φ ⊓ ψ)) : Derives T Γ ψ :=
  raa (impE (h.mono (subset_insert ..)) (impI (hyp (mem_insert_of_mem _ (mem_insert ..)))))

theorem orI₁ (h : Derives T Γ φ) : Derives T Γ (φ ⊔ ψ) :=
  impI (notE (hyp (mem_insert ..)) (h.mono (subset_insert ..)))

theorem orI₂ (h : Derives T Γ ψ) : Derives T Γ (φ ⊔ ψ) := impI (h.mono (subset_insert ..))

/-- **Proof by cases**: what follows from `φ` and also from `ψ` follows from `φ ∨ ψ`. -/
theorem orE (h : Derives T Γ (φ ⊔ ψ)) (h₁ : Derives T (insert φ Γ) χ)
    (h₂ : Derives T (insert ψ Γ) χ) : Derives T Γ χ :=
  byCases h₁ (cut (impE (h.mono (subset_insert ..)) (hyp (mem_insert ..)))
    (h₂.mono (insert_subset_insert (subset_insert ..))))

/-- A biconditional can be derived by deriving each side from the other. -/
theorem iffI (h : Derives T (insert φ Γ) ψ) (h' : Derives T (insert ψ Γ) φ) :
    Derives T Γ (φ.iff ψ) :=
  andI (impI h) (impI h')

theorem iffE₁ (h : Derives T Γ (φ.iff ψ)) (h' : Derives T Γ φ) : Derives T Γ ψ := impE (andE₁ h) h'

theorem iffE₂ (h : Derives T Γ (φ.iff ψ)) (h' : Derives T Γ ψ) : Derives T Γ φ := impE (andE₂ h) h'

/-! ### Quantifiers -/

section Quantifiers

variable {θ : L.BoundedFormula α (n + 1)}

/-- `∀ x, θ` can be derived iff `θ` can be derived with a new variable that does not occur in the
assumptions. -/
theorem _root_.FirstOrderCompleteness.derives_all_iff :
    Derives T Γ θ.all ↔ Derives T (FirstOrderCompleteness.lift '' Γ) θ := by
  refine ⟨fun h => ?_, allI⟩
  have := allE h.lift (var (.inr (Fin.last n)))
  rwa [inst_up_last] at this

/-- An example proves an existence statement. -/
theorem exI (t : L.Term (α ⊕ Fin n)) (h : Derives T Γ (inst θ t)) : Derives T Γ θ.ex :=
  notI (impE (allE (hyp (mem_insert ..)) t) (h.mono (subset_insert ..)))

/-- Use of an existence statement: `ψ` follows if it follows from `θ` with a new variable. -/
theorem exE (h : Derives T Γ θ.ex)
    (h' : Derives T (insert θ (FirstOrderCompleteness.lift '' Γ))
      (FirstOrderCompleteness.lift ψ)) : Derives T Γ ψ := by
  refine raa (impE (h.mono (subset_insert ..)) (allI (notI ?_)))
  rw [image_insert_eq]
  exact impE (hyp (mem_insert_of_mem _ (mem_insert ..)))
    (h'.mono (insert_subset_insert (subset_insert ..)))

end Quantifiers

/-! ### Equality -/

section Equality

variable {r s t : L.Term (α ⊕ Fin n)}

/-- Derivable equations are symmetric. -/
theorem eq_symm (h : Derives T Γ (s.bdEqual t)) : Derives T Γ (t.bdEqual s) := by
  have := eqE ((var (.inr (Fin.last n))).bdEqual (liftTerm s)) h
    (by simpa [inst] using eqI (T := T) (Γ := Γ) s)
  simpa [inst] using this

/-- Derivable equations are transitive. -/
theorem eq_trans (h : Derives T Γ (r.bdEqual s)) (h' : Derives T Γ (s.bdEqual t)) :
    Derives T Γ (r.bdEqual t) := by
  have := eqE ((liftTerm r).bdEqual (var (.inr (Fin.last n)))) h' (by simpa [inst] using h)
  simpa [inst] using this

/-- Leibniz's law for several variables at once: if `σ x = τ x` is derivable for all variables `x`
of the formula `θ`, then `σ` can be replaced by `τ` in it. -/
theorem rewrite {ι : Type*} [Finite ι] (θ : L.BoundedFormula ι 0) {σ τ : ι → L.Term (α ⊕ Fin n)}
    (h : ∀ i, Derives T Γ ((σ i).bdEqual (τ i)))
    (h' : Derives T Γ (FirstOrderCompleteness.sub θ (Sum.elim σ Fin.elim0))) :
    Derives T Γ (FirstOrderCompleteness.sub θ (Sum.elim τ Fin.elim0)) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ S : Finset ι,
      Derives T Γ (FirstOrderCompleteness.sub θ (Sum.elim (S.piecewise τ σ) Fin.elim0)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using h'
    | @insert j S hj ih =>
      have e : ∀ t, inst (FirstOrderCompleteness.sub θ (Sum.elim (fun i => if i = j then
          var (.inr (Fin.last n)) else liftTerm (S.piecewise τ σ i)) Fin.elim0)) t =
            FirstOrderCompleteness.sub θ
              (Sum.elim (fun i => if i = j then t else S.piecewise τ σ i) Fin.elim0) := by
        intro t
        rw [inst, sub_sub]
        congr 1
        funext x
        rcases x with i | i
        · by_cases hi : i = j <;> simp [hi]
        · exact i.elim0
      have e₁ : (fun i => if i = j then σ j else S.piecewise τ σ i) = S.piecewise τ σ := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [hj]
        · simp [hi]
      have e₂ : (fun i => if i = j then τ j else S.piecewise τ σ i) =
          (insert j S).piecewise τ σ := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi, Finset.piecewise, Finset.mem_insert]
      have := eqE _ (h j) (by rw [e (σ j), e₁]; exact ih)
      rwa [e, e₂] at this
  simpa using key Finset.univ

/-- Functions have equal values at equal arguments. -/
theorem eq_func {l : ℕ} (f : L.Functions l) {ts us : Fin l → L.Term (α ⊕ Fin n)}
    (h : ∀ i, Derives T Γ ((ts i).bdEqual (us i))) :
    Derives T Γ ((func f ts).bdEqual (func f us)) := by
  have := rewrite (T := T) (Γ := Γ) (ι := Fin l ⊕ Fin l) (σ := Sum.elim ts ts)
    (τ := Sum.elim ts us)
    ((func f fun i => var (.inl (.inl i))).bdEqual (func f fun i => var (.inl (.inr i))))
    (by rintro (i | i); exacts [eqI _, h i]) (by simpa using eqI _)
  simpa using this

theorem eq_apply₁ (f : L.Functions 1) (h : Derives T Γ (s.bdEqual t)) :
    Derives T Γ ((f.apply₁ s).bdEqual (f.apply₁ t)) :=
  eq_func f fun i => by simpa using h

theorem eq_apply₂ (f : L.Functions 2) {s' t' : L.Term (α ⊕ Fin n)} (h : Derives T Γ (s.bdEqual t))
    (h' : Derives T Γ (s'.bdEqual t')) :
    Derives T Γ ((f.apply₂ s s').bdEqual (f.apply₂ t t')) :=
  eq_func f (Fin.forall_fin_two.2 ⟨h, h'⟩)

/-- Relations hold of equal arguments alike. -/
theorem rel_congr {l : ℕ} (R : L.Relations l) {ts us : Fin l → L.Term (α ⊕ Fin n)}
    (h : ∀ i, Derives T Γ ((ts i).bdEqual (us i))) (h' : Derives T Γ (R.boundedFormula ts)) :
    Derives T Γ (R.boundedFormula us) := by
  have := rewrite (T := T) (Γ := Γ) (R.boundedFormula fun i => var (.inl i)) h (by simpa using h')
  simpa using this

end Equality

end Derives

/-! ### Axioms -/

section Theory

variable {T : L.Theory} {Γ : Set (L.BoundedFormula α n)} {φ : L.BoundedFormula α n}
  {ψ : L.Sentence}

/-- **The deduction theorem for axioms.** -/
theorem derives_insert_theory_iff :
    Derives (insert ψ T) Γ φ ↔ Derives T Γ ((embed ψ).imp φ) := by
  rw [← derives_insert_iff]
  constructor
  · intro h
    induction h with
    | ax h =>
      rcases h with rfl | h
      exacts [.hyp (mem_insert ..), .ax h]
    | hyp h => exact .hyp (mem_insert_of_mem _ h)
    | impI _ ih => exact .impI (by rwa [insert_comm])
    | impE _ _ ih ih' => exact .impE ih ih'
    | raa _ ih => exact .raa (by rwa [insert_comm])
    | allI _ ih => exact .allI (by rwa [image_insert_eq, lift_embed])
    | allE _ t ih => exact .allE ih t
    | eqI t => exact .eqI t
    | eqE φ _ _ ih ih' => exact .eqE φ ih ih'
    | fresh _ ih => exact .fresh (by rwa [image_insert_eq, lift_embed])
  · exact fun h => .cut (.ax (mem_insert ..)) (h.weaken (subset_insert ..) Subset.rfl)

/-- Axioms that are derivable from `T` add nothing to `T`. -/
theorem Derives.cut_theory {T' : L.Theory} (h : Derives T' Γ φ)
    (hT : ∀ ψ ∈ T', Derives (α := α) T (∅ : Set (L.BoundedFormula α 0)) (embed ψ)) :
    Derives T Γ φ := by
  have key : ∀ ψ ∈ T', ∀ {n : ℕ} (Γ : Set (L.BoundedFormula α n)), Derives T Γ (embed ψ) := by
    intro ψ hψ n Γ
    have := (hT ψ hψ).sub (β := α) (m := n) (Sum.elim (fun a => var (.inl a)) Fin.elim0)
    rw [embed_sub] at this
    exact this.mono (by simp)
  induction h with
  | ax h => exact key _ h _
  | hyp h => exact .hyp h
  | impI _ ih => exact .impI ih
  | impE _ _ ih ih' => exact .impE ih ih'
  | raa _ ih => exact .raa ih
  | allI _ ih => exact .allI ih
  | allE _ t ih => exact .allE ih t
  | eqI t => exact .eqI t
  | eqE φ _ _ ih ih' => exact .eqE φ ih ih'
  | fresh _ ih => exact .fresh ih

end Theory

/-! ### Provability and consistency -/

/-- The formula `φ` is derivable from the theory `T` without further assumptions. -/
def Provable (T : L.Theory) (φ : L.BoundedFormula α n) : Prop :=
  Derives T ∅ φ

@[inherit_doc] scoped infixl:51 " ⊢ᵇ " => Provable

/-- The theory `T` is consistent: falsity is not derivable from it. -/
def Consistent (T : L.Theory) : Prop :=
  ¬ T ⊢ᵇ (⊥ : L.Sentence)

section Provable

variable {T T' : L.Theory} {φ ψ : L.BoundedFormula α n} {χ : L.Sentence}

/-- The members of a theory are provable from it. -/
theorem Provable.of_mem (h : χ ∈ T) : T ⊢ᵇ χ := by
  simpa [Provable] using Derives.ax (Γ := (∅ : Set L.Sentence)) h

/-- What is provable from a theory is provable from every larger one. -/
theorem Provable.mono (h : T ⊢ᵇ φ) (hT : T ⊆ T') : T' ⊢ᵇ φ := h.weaken hT Subset.rfl

/-- Modus ponens for provable sentences. -/
theorem Provable.mp (h : T ⊢ᵇ φ.imp ψ) (h' : T ⊢ᵇ φ) : T ⊢ᵇ ψ := h.impE h'

/-- What is provable in `T` is provable from finitely many axioms of `T`. -/
theorem Provable.exists_finite (h : T ⊢ᵇ φ) : ∃ T₀ ⊆ T, T₀.Finite ∧ T₀ ⊢ᵇ φ := by
  obtain ⟨T₀, hT, Γ₀, hΓ, fT, -, h⟩ := Derives.exists_finite h
  exact ⟨T₀, hT, fT, by rwa [subset_empty_iff.1 hΓ] at h⟩

/-- Terms can be put for the variables of a provable formula. -/
theorem Provable.sub (h : T ⊢ᵇ φ) (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) :
    T ⊢ᵇ FirstOrderCompleteness.sub φ σ := by
  simpa [Provable] using Derives.sub h σ

/-- **Generalisation**: a formula is provable iff its generalisation over the last variable is. -/
theorem provable_all_iff {φ : L.BoundedFormula α (n + 1)} : T ⊢ᵇ φ.all ↔ T ⊢ᵇ φ := by
  rw [Provable, derives_all_iff, image_empty, Provable]

/-- A formula is provable iff its generalisation over all bound variables in scope is. -/
theorem provable_alls_iff : ∀ {n : ℕ} {φ : L.BoundedFormula α n}, T ⊢ᵇ φ.alls ↔ T ⊢ᵇ φ
  | 0, _ => Iff.rfl
  | _ + 1, φ => (provable_alls_iff (φ := φ.all)).trans provable_all_iff

/-- A sentence is provable as a formula in any context iff it is provable as a sentence. -/
theorem provable_embed_iff : T ⊢ᵇ (embed χ : L.BoundedFormula α n) ↔ T ⊢ᵇ χ := by
  refine ⟨fun h => ?_, fun h => h.sub _⟩
  have : T ⊢ᵇ (embed χ : L.BoundedFormula Empty 1) := by
    simpa using h.sub (β := Empty) (m := 1) fun _ => var (.inr 0)
  refine Derives.fresh ?_
  rw [image_empty, ← embed_eq_self χ, lift_embed]
  exact this

/-- **The deduction theorem** for provability. -/
theorem provable_insert_iff {ψ : L.Sentence} : insert χ T ⊢ᵇ ψ ↔ T ⊢ᵇ χ.imp ψ := by
  rw [Provable, derives_insert_theory_iff, embed_eq_self, Provable]

/-- A theory is inconsistent iff every sentence is provable from it. -/
theorem not_consistent_iff : ¬ Consistent T ↔ ∀ ψ : L.Sentence, T ⊢ᵇ ψ :=
  ⟨fun h _ => (Classical.not_not.1 h).botE, fun h h' => h' (h ⊥)⟩

/-- A sentence is provable from `T` iff `T` becomes inconsistent with its negation. -/
theorem provable_iff_not_consistent : T ⊢ᵇ χ ↔ ¬ Consistent (insert χ.not T) := by
  rw [Consistent, Classical.not_not, provable_insert_iff]
  exact ⟨fun h => .notI (.notE (.hyp (mem_insert ..)) (Derives.mono h (empty_subset _))), .not_not⟩

/-- A sentence is consistent with `T` iff its negation is not provable from `T`. -/
theorem consistent_insert_iff : Consistent (insert χ T) ↔ ¬ T ⊢ᵇ χ.not := by
  rw [Consistent, provable_insert_iff]; rfl

/-- A part of a consistent theory is consistent. -/
theorem Consistent.mono (h : Consistent T') (hT : T ⊆ T') : Consistent T :=
  fun h' => h (h'.mono hT)

/-- **Finite character of consistency.** -/
theorem consistent_iff_finite : Consistent T ↔ ∀ T₀ ⊆ T, T₀.Finite → Consistent T₀ := by
  refine ⟨fun h T₀ hT _ => h.mono hT, fun h h' => ?_⟩
  obtain ⟨T₀, hT, fT, h'⟩ := h'.exists_finite
  exact h T₀ hT fT h'

end Provable

end FirstOrderCompleteness
