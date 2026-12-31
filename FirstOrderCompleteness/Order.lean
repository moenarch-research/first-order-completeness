/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FirstOrderCompleteness.Effective
public import Mathlib.ModelTheory.Order
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The theory of dense linear orders is decidable

An application of the results on enumeration. Mathlib proves that the theory of dense linear orders
without endpoints is complete. It has finitely many axioms. So it is decidable, and it is also
decidable which sentences about `≤` are true for the rational numbers.

* `primcodableOfFinite`: a coding by numbers for a finite type.
* `computablePred_dlo`: the theory of dense linear orders without endpoints is decidable.
* `computablePred_realize_order`: truth in a dense linear order without endpoints is decidable, for
  example in `ℚ` or in `ℝ`.
-/

@[expose] public section

namespace FirstOrderCompleteness

open FirstOrder FirstOrder.Language

/-- A coding by numbers for a finite type. It uses an arbitrary order of the elements. -/
@[implicit_reducible]
noncomputable def primcodableOfFinite (X : Type*) [Finite X] : Primcodable X :=
  .ofEquiv (Fin (Nat.card X)) (Finite.equivFin X)

/-- There are no function symbols for orders. -/
instance : IsEmpty (Σ k, Language.order.Functions k) :=
  ⟨fun f => isEmptyElim f.2⟩

/-- The language of orders has no function symbols. -/
noncomputable scoped instance primcodableOrderFunctions :
    Primcodable (Σ k, Language.order.Functions k) :=
  primcodableOfFinite _

/-- The language of orders has one relation symbol. -/
noncomputable scoped instance primcodableOrderRelations :
    Primcodable (Σ k, Language.order.Relations k) :=
  primcodableOfFinite _

/-- The theory of dense linear orders without end points has finitely many axioms. -/
theorem finite_dlo : Language.order.dlo.Finite := by
  simp [dlo, linearOrderTheory, partialOrderTheory, preorderTheory]

/-- **The theory of dense linear orders without endpoints is decidable.** -/
theorem computablePred_dlo :
    ComputablePred fun φ : Language.order.Sentence => Language.order.dlo ⊨ᵇ φ :=
  computablePred_models_of_isComplete (rePred_of_finite finite_dlo) dlo_isComplete

/-- **Truth in a dense linear order without endpoints is decidable**, for example in `ℚ`. -/
theorem computablePred_realize_order (M : Type*) [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
    [NoMaxOrder M] [Nonempty M] :
    letI := orderStructure M
    ComputablePred fun φ : Language.order.Sentence => M ⊨ φ :=
  letI := orderStructure M
  haveI : Language.order.OrderedStructure M := ⟨fun _ => Iff.rfl⟩
  computablePred_realize_of_isComplete (rePred_of_finite finite_dlo) dlo_isComplete M

end FirstOrderCompleteness
