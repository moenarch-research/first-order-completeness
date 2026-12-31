/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FirstOrderCompleteness.Calculus
public import Mathlib.ModelTheory.Satisfiability

/-!
# Soundness

What is derivable is true: in every nonempty structure in which the axioms are true, the conclusion
of a derivation holds under every assignment that makes the assumptions true. So a single structure
can show that something is not derivable.

* `Derives.sound`: soundness for derivations with assumptions.
* `Provable.models`: if `T ⊢ᵇ φ` then `T ⊨ᵇ φ`, in the sense of Mathlib.
* `not_provable_of_model`: a model of `T` in which a sentence is false shows that `T` does not prove
  the sentence.
* `consistent_of_model`: a theory with a model is consistent.
-/

@[expose] public section

universe u v w

namespace FirstOrderCompleteness

open FirstOrder FirstOrder.Language Set

variable {L : Language.{u, v}} {α : Type w} {n : ℕ} {T : L.Theory}

/-- **Soundness**, for derivations with assumptions. -/
theorem Derives.sound {Γ : Set (L.BoundedFormula α n)} {φ : L.BoundedFormula α n}
    (h : Derives T Γ φ) (M : Type*) [L.Structure M] [M ⊨ T] [Nonempty M] (v : α → M)
    (xs : Fin n → M) (hΓ : ∀ ψ ∈ Γ, ψ.Realize v xs) : φ.Realize v xs := by
  induction h with
  | ax h => exact (realize_embed ..).2 (T.realize_sentence_of_mem h)
  | hyp h => exact hΓ _ h
  | impI _ ih => exact fun h => ih _ (by simpa using ⟨h, hΓ⟩)
  | impE _ _ ih ih' => exact ih _ hΓ (ih' _ hΓ)
  | raa _ ih => exact by_contra fun h => ih _ (by simpa using ⟨h, hΓ⟩)
  | allI _ ih => exact fun a => ih _ (by simpa using hΓ)
  | allE _ t ih => exact (realize_inst ..).2 (ih _ hΓ _)
  | eqI t => rfl
  | eqE φ _ _ ih ih' =>
    have h₁ := ih _ hΓ
    have h₂ := (realize_inst ..).1 (ih' _ hΓ)
    rw [BoundedFormula.realize_bdEqual] at h₁
    exact (realize_inst ..).2 (h₁ ▸ h₂)
  | fresh _ ih =>
    exact (realize_lift _ _ _ (Classical.arbitrary M)).1 (ih _ (by simpa using hΓ))

/-- **Soundness**: a provable formula is a consequence of the axioms in the sense of Mathlib. -/
theorem Provable.models {φ : L.BoundedFormula α n} (h : T ⊢ᵇ φ) : T ⊨ᵇ φ :=
  fun M v xs => Derives.sound h M v xs (by simp)

/-- A sentence that is false in some nonempty model of `T` is not provable from `T`. -/
theorem not_provable_of_model {φ : L.Sentence} (M : Type*) [L.Structure M] [M ⊨ T] [Nonempty M]
    (h : ¬ M ⊨ φ) : ¬ T ⊢ᵇ φ :=
  fun h' => h (h'.models.realize_sentence M)

/-- A theory with a nonempty model is consistent. -/
theorem consistent_of_model (T : L.Theory) (M : Type*) [L.Structure M] [M ⊨ T] [Nonempty M] :
    Consistent T :=
  not_provable_of_model M (Sentence.not_realize_bot M)

end FirstOrderCompleteness
