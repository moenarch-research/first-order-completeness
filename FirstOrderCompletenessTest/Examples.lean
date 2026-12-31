/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FirstOrderCompleteness
import Mathlib.ModelTheory.Graph
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Worked examples

Derivations in the calculus, written rule by rule, in the theories of orders, groups and graphs. And
uses of the completeness theorem, where a proof about all models gives a derivation.
-/

namespace FirstOrderCompleteness.Examples

open FirstOrder FirstOrder.Language Set
open Derives

/-! ## Rules with a stated result

Instances of a formula are computed by `simp`. The two lemmas below leave the result to be
stated. -/

universe u v w

variable {L : Language.{u, v}} {α : Type w} {n : ℕ} {T : L.Theory}
  {Γ : Set (L.BoundedFormula α n)}

theorem allE' {φ : L.BoundedFormula α (n + 1)} {ψ : L.BoundedFormula α n} (h : Derives T Γ φ.all)
    (t : L.Term (α ⊕ Fin n)) (e : inst φ t = ψ) : Derives T Γ ψ := e ▸ allE h t

theorem exI' {φ : L.BoundedFormula α (n + 1)} {ψ : L.BoundedFormula α n} (t : L.Term (α ⊕ Fin n))
    (h : Derives T Γ ψ) (e : inst φ t = ψ) : Derives T Γ φ.ex := exI t (e ▸ h)

/-- Computes instances of concrete formulas. -/
macro "compute" : tactic => `(tactic| simp [inst, embed, lift, up_inr, single_inr])

/-! ## 1. Something exists

The calculus proves this although the language may have no constants. -/

example : (∅ : L.Theory) ⊢ᵇ (∃' ((&0).bdEqual &0) : L.Sentence) := by
  refine Derives.fresh ?_
  exact exI (&0) (by simpa [inst] using! eqI (&0))

/-! ## 2. Equality is symmetric -/

example : (∅ : L.Theory) ⊢ᵇ (∀' ∀' ((&0).bdEqual &1 ⟹ (&1).bdEqual &0) : L.Sentence) :=
  provable_all_iff.2 <| provable_all_iff.2 <| impI <| eq_symm <| hyp (mem_insert ..)

/-! ## 3. Quantifiers change places in one direction -/

example : (∅ : Language.graph.Theory) ⊢ᵇ
    ((∃' ∀' adj.boundedFormula₂ (&0) &1) ⟹ ∀' ∃' adj.boundedFormula₂ (&1) &0 :
      Language.graph.Sentence) := by
  refine impI (allI ?_)
  rw [image_insert_eq, image_empty]
  refine exE (hyp (mem_insert ..)) ?_
  refine exI' (ψ := adj.boundedFormula₂ (&1) &0) (&1) ?_ (by compute)
  exact allE' (hyp (mem_insert ..)) (&0) (by compute)

/-! ## 4. The drinker paradox

Classical logic proves `∃ x, (P x → ∀ y, P y)`. Here `P x` is "`x` is adjacent to itself". -/

example : (∅ : Language.graph.Theory) ⊢ᵇ
    (∃' (adj.boundedFormula₂ (&0) &0 ⟹ ∀' adj.boundedFormula₂ (&1) &1) :
      Language.graph.Sentence) := by
  refine Derives.fresh ?_
  rw [image_empty]
  refine raa ?_
  -- the assumption that there is no such `x` proves `∀ y, P y`
  have h : Derives (∅ : Language.graph.Theory)
      {(lift (∃' (adj.boundedFormula₂ (&0) &0 ⟹ ∀' adj.boundedFormula₂ (&1) &1) :
        Language.graph.Sentence)).not} (∀' adj.boundedFormula₂ (&1) &1) := by
    refine allI (raa (impE (φ := lift (lift (∃' (adj.boundedFormula₂ (&0) &0 ⟹
      ∀' adj.boundedFormula₂ (&1) &1) : Language.graph.Sentence)))
        (hyp (mem_insert_of_mem _ ⟨_, rfl, rfl⟩)) ?_))
    refine exI' (ψ := adj.boundedFormula₂ (&1) &1 ⟹ ∀' adj.boundedFormula₂ (&2) &2) (&1) ?_
      (by compute)
    exact impI (notE (hyp (mem_insert_of_mem _ (mem_insert ..))) (hyp (mem_insert ..)))
  rw [insert_empty_eq]
  refine impE (hyp rfl) ?_
  exact exI' (ψ := adj.boundedFormula₂ (&0) &0 ⟹ ∀' adj.boundedFormula₂ (&1) &1) (&0)
    (impI (h.mono (subset_insert ..))) (by compute)

/-! ## 5. Linear orders: what is not above is below -/

example : Language.order.linearOrderTheory ⊢ᵇ
    (∀' ∀' (∼((&1 : Language.order.Term _).le &0) ⟹ (&0 : Language.order.Term _).le &1) :
      Language.order.Sentence) := by
  refine provable_all_iff.2 (provable_all_iff.2 (impI ?_))
  have h : Derives Language.order.linearOrderTheory
      {∼((&1 : Language.order.Term (Empty ⊕ Fin 2)).le &0)}
      ((&0 : Language.order.Term _).le &1 ⊔ (&1 : Language.order.Term _).le &0) := by
    refine allE' (allE' (ax (ψ := (leSymb : Language.order.Relations 2).total) (mem_insert ..))
      (&0) rfl) (&1) ?_
    simp [Term.le, inst, up_inr, single_inr]
  rw [insert_empty_eq]
  exact orE h (hyp (mem_insert ..))
    (notE (hyp (mem_insert_of_mem _ rfl)) (hyp (mem_insert ..)))

/-! ## 6. Graphs: neighbours are different -/

example : Theory.simpleGraph ⊢ᵇ
    (∀' ∀' (adj.boundedFormula₂ (&0) &1 ⟹ ∼((&0).bdEqual &1)) : Language.graph.Sentence) := by
  refine provable_all_iff.2 (provable_all_iff.2 (impI (notI ?_)))
  refine impE (φ := adj.boundedFormula₂ (&1) &1) ?_ ?_
  · exact allE' (ax (ψ := adj.irreflexive) (mem_insert ..)) (&1) (by compute; rfl)
  -- Leibniz's law for the formula "`z` is adjacent to `y`" with a new variable `z`
  · have := eqE (adj.boundedFormula₂ (&2) &1) (hyp (T := Theory.simpleGraph) (mem_insert ((&0 :
      Language.graph.Term (Empty ⊕ Fin 2)).bdEqual &1) {adj.boundedFormula₂ (&0) &1}))
      (by simpa [inst] using! hyp (mem_insert_of_mem _ rfl))
    simpa [inst] using! this

/-! ## 7. Groups: an element that is its own square is the unit -/

/-- the function symbols of the language of groups -/
inductive GroupFunc : ℕ → Type
  /-- the unit -/
  | one : GroupFunc 0
  /-- the inverse -/
  | inv : GroupFunc 1
  /-- the product -/
  | mul : GroupFunc 2

/-- the language of groups -/
def group : Language := ⟨GroupFunc, fun _ => Empty⟩

/-- the unit as a term -/
def one {α : Type*} : group.Term α := Constants.term (L := group) GroupFunc.one
/-- the inverse of a term -/
def inv {α : Type*} (s : group.Term α) : group.Term α := Functions.apply₁ (L := group) .inv s
/-- the product of two terms -/
def mul {α : Type*} (s t : group.Term α) : group.Term α := Functions.apply₂ (L := group) .mul s t

@[simp] theorem one_subst {α β : Type*} (σ : α → group.Term β) : one.subst σ = one :=
  constant_subst ..
@[simp] theorem inv_subst {α β : Type*} (s) (σ : α → group.Term β) :
    (inv s).subst σ = inv (s.subst σ) := apply₁_subst ..
@[simp] theorem liftTerm_inv {α : Type*} {n : ℕ} (s : group.Term (α ⊕ Fin n)) :
    liftTerm (inv s) = inv (liftTerm s) := liftTerm_apply₁ ..
@[simp] theorem mul_subst {α β : Type*} (s t) (σ : α → group.Term β) :
    (mul s t).subst σ = mul (s.subst σ) (t.subst σ) := apply₂_subst ..

/-- associativity -/
def assoc : group.Sentence :=
  ∀' ∀' ∀' ((mul (mul (&0) (&1)) (&2)).bdEqual (mul (&0) (mul (&1) (&2))))
/-- the unit law on the left -/
def oneMul : group.Sentence := ∀' ((mul one (&0)).bdEqual (&0))
/-- the law of inverses on the left -/
def invMul : group.Sentence := ∀' ((mul (inv (&0)) (&0)).bdEqual one)

/-- the axioms for groups -/
def groupTheory : group.Theory := {assoc, oneMul, invMul}

theorem idem_eq_one : groupTheory ⊢ᵇ
    (∀' ((mul (&0) (&0)).bdEqual (&0) ⟹ (&0).bdEqual one) : group.Sentence) := by
  refine provable_all_iff.2 (impI ?_)
  rw [insert_empty_eq]
  set Γ : Set (group.BoundedFormula Empty 1) := {(mul (&0) (&0)).bdEqual (&0)}
  -- the axioms for the element `x`
  have h₁ : Derives groupTheory Γ ((mul one (&0)).bdEqual (&0)) :=
    allE' (ax (ψ := oneMul) (by simp [groupTheory])) (&0) (by simp [inst, up_inr, single_inr])
  have h₂ : Derives groupTheory Γ ((mul (inv (&0)) (&0)).bdEqual one) :=
    allE' (ax (ψ := invMul) (by simp [groupTheory])) (&0) (by simp [inst, up_inr, single_inr])
  have h₃ : Derives groupTheory Γ ((mul (mul (inv (&0)) (&0)) (&0)).bdEqual
      (mul (inv (&0)) (mul (&0) (&0)))) :=
    allE' (allE' (allE' (ax (ψ := assoc) (by simp [groupTheory])) (inv (&0)) rfl) (&0) rfl) (&0)
      (by simp [inst, up_inr, single_inr])
  have hx : Derives groupTheory Γ ((mul (&0) (&0)).bdEqual (&0)) := hyp rfl
  -- `x = 1 x = (x⁻¹ x) x = x⁻¹ (x x) = x⁻¹ x = 1`
  exact eq_trans (eq_symm h₁) <| eq_trans (eq_apply₂ _ (eq_symm h₂) (eqI _)) <|
    eq_trans h₃ <| eq_trans (eq_apply₂ _ (eqI _) hx) h₂

/-! ## 8. A derivation from a proof about models

If every element of a group is its own inverse, then the group is commutative. The proof is ordinary
algebra in a model. The completeness theorem says that there is a derivation. -/

/-- every element is its own inverse -/
def exponentTwo : group.Sentence := ∀' ((mul (&0) (&0)).bdEqual one)
/-- commutativity -/
def comm : group.Sentence := ∀' ∀' ((mul (&0) (&1)).bdEqual (mul (&1) (&0)))

section Models

variable {M : Type*} [group.Structure M]

/-- the unit of a structure -/
abbrev one' (M : Type*) [group.Structure M] : M := Structure.funMap (L := group) GroupFunc.one ![]
/-- the inverse in a structure -/
abbrev inv' (x : M) : M := Structure.funMap (L := group) GroupFunc.inv ![x]
/-- the product in a structure -/
abbrev mul' (x y : M) : M := Structure.funMap (L := group) GroupFunc.mul ![x, y]

@[simp] theorem realize_one {α : Type*} (v : α → M) : one.realize v = one' M :=
  congrArg (Structure.funMap (L := group) GroupFunc.one) (Subsingleton.elim _ _)
@[simp] theorem realize_inv {α : Type*} (v : α → M) (s) : (inv s).realize v = inv' (s.realize v) :=
  Term.realize_functions_apply₁
@[simp] theorem realize_mul {α : Type*} (v : α → M) (s t) :
    (mul s t).realize v = mul' (s.realize v) (t.realize v) :=
  Term.realize_functions_apply₂

theorem realize_assoc : M ⊨ assoc ↔ ∀ x y z : M, mul' (mul' x y) z = mul' x (mul' y z) := by
  simp [assoc, Sentence.Realize, Formula.Realize]
  rfl
theorem realize_oneMul : M ⊨ oneMul ↔ ∀ x : M, mul' (one' M) x = x := by
  simp [oneMul, Sentence.Realize, Formula.Realize]
  rfl
theorem realize_invMul : M ⊨ invMul ↔ ∀ x : M, mul' (inv' x) x = one' M := by
  simp [invMul, Sentence.Realize, Formula.Realize]
  rfl
theorem realize_exponentTwo : M ⊨ exponentTwo ↔ ∀ x : M, mul' x x = one' M := by
  simp [exponentTwo, Sentence.Realize, Formula.Realize]
  rfl
theorem realize_comm : M ⊨ comm ↔ ∀ x y : M, mul' x y = mul' y x := by
  simp [comm, Sentence.Realize, Formula.Realize]
  rfl

end Models

theorem comm_of_exponentTwo : groupTheory ⊢ᵇ (exponentTwo ⟹ comm : group.Sentence) := by
  rw [← provable_insert_iff, provable_iff_models, Theory.models_sentence_iff]
  intro M
  have h : M ⊨ insert exponentTwo groupTheory := M.is_model
  simp only [groupTheory, Theory.model_insert_iff, Theory.model_singleton_iff, realize_exponentTwo,
    realize_assoc, realize_oneMul, realize_invMul] at h
  obtain ⟨h₂, ha, h₁, hi⟩ := h
  rw [realize_comm]
  let : Mul M := ⟨mul'⟩
  let : One M := ⟨one' M⟩
  let : Inv M := ⟨inv'⟩
  let : Group M := Group.ofLeftAxioms ha h₁ hi
  have key : ∀ x : M, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (h₂ x)
  intro x y
  change x * y = y * x
  rw [← key (x * y), mul_inv_rev, key, key]

/-! ## 9. Compactness

What is true in all infinite structures follows from finitely many of the sentences "there are at
least `n` elements". -/

example {φ : L.Sentence} (h : L.infiniteTheory ⊨ᵇ φ) :
    ∃ T₀ : Finset L.Sentence, (T₀ : L.Theory) ⊆ L.infiniteTheory ∧ (T₀ : L.Theory) ⊨ᵇ φ :=
  models_iff_exists_finset.1 h

/-! ## 10. A complete theory proves what is true in one model -/

example (φ : Language.order.Sentence) :
    letI := orderStructure ℚ
    Language.order.dlo ⊢ᵇ φ ↔ ℚ ⊨ φ :=
  letI := orderStructure ℚ
  haveI : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  provable_iff_realize dlo_isComplete ℚ

example :
    letI := orderStructure ℚ
    ComputablePred fun φ : Language.order.Sentence => ℚ ⊨ φ :=
  computablePred_realize_order ℚ

/-! ## 11. The theorems of group theory are recursively enumerable -/

instance : Finite (Σ k, group.Functions k) :=
  .of_surjective (α := Fin 3) ![⟨0, .one⟩, ⟨1, .inv⟩, ⟨2, .mul⟩] (by
    rintro ⟨_, _ | _ | _⟩
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

instance : IsEmpty (Σ k, group.Relations k) := ⟨fun R => Empty.elim R.2⟩

noncomputable instance : Primcodable (Σ k, group.Functions k) := primcodableOfFinite _
noncomputable instance : Primcodable (Σ k, group.Relations k) := primcodableOfFinite _

example : REPred fun φ : group.Sentence => groupTheory ⊨ᵇ φ :=
  rePred_models (rePred_of_finite (by simp [groupTheory]))

end FirstOrderCompleteness.Examples
