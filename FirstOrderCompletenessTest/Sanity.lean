/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FirstOrderCompleteness
import Mathlib.ModelTheory.Graph
import Mathlib.Basic.Real.Basic
import Mathlib.Computability.Halting
import FirstOrderCompletenessTest.Examples
import Lean.Elab.Command

/-!
# Checks of the definitions

Finite structures show that certain sentences are not derivable. The rules are checked for the usual
mistakes with variables. And a program checks that the proof of compactness does not use the
ultraproducts of Mathlib.
-/

namespace FirstOrderCompleteness.Sanity

open FirstOrder FirstOrder.Language Set

/-! ## Substitution does not capture variables -/

/-- "some `y` is adjacent to `x`", with `x` in scope -/
def hasNeighbour : Language.graph.BoundedFormula Empty 1 := ∃' adj.boundedFormula₂ (&0) &1

-- With one more variable in scope the bound variable has the number 2.
example : lift hasNeighbour = ∃' adj.boundedFormula₂ (&0) &2 := by
  simp [hasNeighbour, lift, up_inr]

-- If a variable `&1` in scope is put for `x`, then the quantifier does not catch it.
example : sub hasNeighbour (fun _ => var (.inr 1) : _ → Language.graph.Term (Empty ⊕ Fin 2)) =
    ∃' adj.boundedFormula₂ (&1) &2 := by
  simp [hasNeighbour, up_inr]

-- Mathlib's `castLE` changes the scope of a formula and keeps the numbers of its bound variables.
-- For a formula with a quantifier the result is not `lift`: here `&1` is no longer bound by `∃'`.
example : hasNeighbour.castLE (Nat.le_succ 1) = ∃' adj.boundedFormula₂ (&0) &1 := by
  have h : (adj.boundedFormula₂ (&0) &1 : Language.graph.BoundedFormula Empty 2).castLE
      (Nat.le_succ 2) = adj.boundedFormula₂ (&0) &1 :=
    congrArg (BoundedFormula.rel adj) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  exact congrArg (fun φ : Language.graph.BoundedFormula Empty 3 => φ.not.all.not) h

/-- Every type is a structure for the language without symbols. -/
local instance (M : Type) : Language.empty.Structure M := ⟨fun f => f.elim, fun R => R.elim⟩

/-! ## Structures without elements are excluded -/

-- The calculus proves that there is something. This is false in the empty structure, and soundness
-- is stated for nonempty structures.
example : (∅ : Language.empty.Theory) ⊢ᵇ (∃' ((&0).bdEqual &0) : Language.empty.Sentence) :=
  Derives.fresh (Derives.exI (&0) (by simpa [inst] using! Derives.eqI (&0)))

example : ¬ Empty ⊨ (∃' ((&0).bdEqual &0) : Language.empty.Sentence) := by
  simp [Sentence.Realize, Formula.Realize]

/-! ## The rule for a variable that does not occur -/

section Fresh

universe u v w

variable {L : Language.{u, v}} {α : Type w} {n : ℕ} {T : L.Theory}

-- If there is a term in the context, the rule `fresh` follows from the rules for the quantifier. So
-- it adds nothing except that structures have elements.
example {Γ : Set (L.BoundedFormula α n)} {φ : L.BoundedFormula α n} (t : L.Term (α ⊕ Fin n))
    (h : Derives T (lift '' Γ) (lift φ)) : Derives T Γ φ := by
  simpa using Derives.allE (.allI h) t

end Fresh

/-! ## The coding of formulas -/

section Coding

variable (L : Language) [Primcodable (Σ k, L.Functions k)] [Primcodable (Σ k, L.Relations k)]
  [EffectiveLanguage L]

-- The number of a formula is the number of its word in prefix notation.
example {n : ℕ} (φ : L.BoundedFormula Empty n) :
    Encodable.encode φ = Encodable.encode (code φ) := rfl

/-- falsity with `k` negations -/
def negations (k : ℕ) : L.Sentence := (fun φ => φ.not)^[k] ⊥

omit [Primcodable (Σ k, L.Functions k)] [Primcodable (Σ k, L.Relations k)] [EffectiveLanguage L] in
theorem negations_injective : Function.Injective (negations L) := by
  intro k
  induction k with
  | zero =>
    rintro (_ | m) h
    · rfl
    · rw [negations, negations, Function.iterate_succ_apply'] at h; cases h
  | succ k ih =>
    rintro (_ | m) h
    · rw [negations, negations, Function.iterate_succ_apply'] at h; cases h
    · simp only [negations, Function.iterate_succ_apply'] at h
      injection h with _ h
      exact congrArg _ (ih h)

theorem primrec_negations : Primrec (negations L) :=
  Primrec.nat_iterate .id (.const ⊥) (.mk (primrec_not.comp .snd))

-- Not every set of sentences is recursively enumerable: the coding does not make the theorems on
-- enumerability empty.
example : ∃ p : L.Sentence → Prop, ¬ REPred p := by
  let halts (c : Nat.Partrec.Code) : Prop := ¬ (c.eval 0).Dom
  refine ⟨fun φ => ∃ c, φ = negations L (Encodable.encode c) ∧ halts c, fun h => ?_⟩
  refine ComputablePred.halting_problem_not_re 0 ?_
  refine (rePred_comp h ((primrec_negations L).comp .encode).to_comp).of_eq fun c =>
    ⟨?_, fun h => ⟨c, rfl, h⟩⟩
  rintro ⟨d, hd, h⟩
  rwa [Encodable.encode_injective (negations_injective L hd)]

end Coding

/-! ## Sentences that are not derivable -/

/-- there are two different things -/
def two : Language.empty.Sentence := ∃' ∃' ∼((&0).bdEqual &1)

-- Pure logic does not say how many things there are.
example : ¬ (∅ : Language.empty.Theory) ⊢ᵇ two :=
  not_provable_of_model Unit (by simp [two, Sentence.Realize, Formula.Realize])

example : ¬ (∅ : Language.empty.Theory) ⊢ᵇ two.not :=
  not_provable_of_model Bool (by simp [two, Sentence.Realize, Formula.Realize, Fin.snoc])

-- So the empty theory is consistent and not complete.
example : Consistent (∅ : Language.empty.Theory) := consistent_of_model _ Unit

section Graphs

/-- every vertex has a neighbour -/
def total : Language.graph.Sentence := ∀' ∃' adj.boundedFormula₂ (&0) &1
/-- some vertex is a neighbour of all -/
def dominating : Language.graph.Sentence := ∃' ∀' adj.boundedFormula₂ (&1) &0

theorem realize_total {V : Type*} (G : SimpleGraph V) :
    letI := G.structure
    V ⊨ total ↔ ∀ x, ∃ y, G.Adj x y := by
  let := G.structure
  simp only [total, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_rel₂]
  rfl

-- A graph with one vertex and a graph with two vertices and an edge: the axioms for simple graphs
-- decide neither `total` nor its negation.
example : ¬ Theory.simpleGraph ⊢ᵇ total :=
  let := (⊥ : SimpleGraph Unit).structure
  not_provable_of_model Unit (by rw [realize_total]; simp)

example : ¬ Theory.simpleGraph ⊢ᵇ total.not :=
  let := (⊤ : SimpleGraph Bool).structure
  not_provable_of_model Bool (by
    rw [Sentence.realize_not, realize_total, not_not]
    exact fun x => ⟨!x, by simp⟩)

-- Quantifiers change places in one direction only. The other direction is in `Examples.lean`.
example : ¬ (∅ : Language.graph.Theory) ⊢ᵇ (total ⟹ dominating) := by
  let := (⊤ : SimpleGraph Bool).structure
  refine not_provable_of_model Bool fun h => ?_
  have h₁ : Bool ⊨ total := (realize_total _).2 fun x => ⟨!x, by simp⟩
  have h₂ : ∃ x, ∀ y, (⊤ : SimpleGraph Bool).Adj y x := by
    have := h h₁
    simp only [dominating, BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_rel₂] at this
    exact this
  obtain ⟨x, hx⟩ := h₂
  exact (hx x).ne rfl

/-- the graph with the vertices 0, 1, 2 and one edge, between 0 and 1 -/
def oneEdge : SimpleGraph (Fin 3) where
  Adj x y := x ≠ y ∧ x ≠ 2 ∧ y ≠ 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

-- The variable in a generalisation must not occur in the assumptions: from "`x` has a neighbour" it
-- does not follow that everything has one.
example : ¬ Derives (∅ : Language.graph.Theory) {hasNeighbour}
    (∀' ∃' adj.boundedFormula₂ (&1) &2) := by
  let := oneEdge.structure
  intro h
  have h := h.sound (Fin 3) Empty.elim (fun _ => 0) (by
    simp only [mem_singleton_iff, forall_eq, hasNeighbour, BoundedFormula.realize_ex,
      BoundedFormula.realize_rel₂]
    exact ⟨1, by decide, by decide, by decide⟩) 2
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_rel₂] at h
  obtain ⟨y, -, h, -⟩ := h
  exact h rfl

-- The generalisation of the assumption itself is a different matter: `x` stays free there.
example : Derives (∅ : Language.graph.Theory) {hasNeighbour} (lift hasNeighbour).all :=
  .allI (.hyp ⟨_, rfl, rfl⟩)

end Graphs

section Groups

open Examples

/-- the permutations of three things as a structure for the language of groups -/
local instance : group.Structure (Equiv.Perm (Fin 3)) where
  funMap := fun
    | .one, _ => 1
    | .inv, x => (x 0)⁻¹
    | .mul, x => x 0 * x 1
  RelMap := fun R => R.elim

theorem perm_model : Equiv.Perm (Fin 3) ⊨ groupTheory := by
  simp only [groupTheory, Theory.model_insert_iff, Theory.model_singleton_iff, realize_assoc,
    realize_oneMul, realize_invMul]
  exact ⟨mul_assoc, one_mul, inv_mul_cancel⟩

-- The group axioms do not prove commutativity. The model is the smallest group that is not
-- commutative.
example : ¬ groupTheory ⊢ᵇ comm :=
  have := perm_model
  not_provable_of_model (Equiv.Perm (Fin 3)) (by
    rw [realize_comm]
    exact fun h => absurd (h (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide))

example : Consistent groupTheory :=
  have := perm_model
  consistent_of_model _ (Equiv.Perm (Fin 3))

end Groups

section Orders

/-- between two different things there is a third one -/
def dense : Language.order.Sentence := Language.order.denselyOrderedSentence

-- The axioms of linear orders do not prove density: the order with two elements is not dense.
example : ¬ Language.order.linearOrderTheory ⊢ᵇ dense := by
  let := orderStructure Bool
  have : Language.order.OrderedStructure Bool := ⟨fun _ => Iff.rfl⟩
  refine not_provable_of_model Bool ?_
  rw [dense, realize_denselyOrdered_iff]
  intro h
  obtain ⟨b, h₁, h₂⟩ := h.dense false true (by decide)
  revert h₁ h₂
  cases b <;> decide

-- They do not prove the opposite either.
example : ¬ Language.order.linearOrderTheory ⊢ᵇ dense.not := by
  let := orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  refine not_provable_of_model ℚ ?_
  rw [Sentence.realize_not, not_not, dense, realize_denselyOrdered_iff]
  infer_instance

-- Dense linear orders without endpoints have a countable model, without a look at `ℚ`.
example : ∃ M : Theory.ModelType.{0, 0, 0} Language.order.dlo, Countable M := by
  obtain ⟨M, hM⟩ := exists_model_card_le dlo_isComplete.1
  refine ⟨M, Cardinal.mk_le_aleph0_iff.1 (hM.trans (max_le le_rfl ?_))⟩
  exact Cardinal.mk_le_aleph0_iff.2 inferInstance

end Orders

/-! ## Consistency and completeness -/

-- A theory with a contradiction is not consistent. It proves everything and has no model.
example (φ : Language.empty.Sentence) : ({two, two.not} : Language.empty.Theory) ⊢ᵇ φ :=
  .botE (Provable.mp (.of_mem (Set.mem_insert_of_mem _ rfl)) (.of_mem (Set.mem_insert ..)))

example : ¬ ({two, two.not} : Language.empty.Theory).IsSatisfiable := by
  rw [← consistent_iff_isSatisfiable]
  exact not_not.2
    (Provable.mp (.of_mem (Set.mem_insert_of_mem _ rfl)) (.of_mem (Set.mem_insert ..)))

-- The hypotheses of `exists_isHenkin` hold for the empty set of formulas, so sets with witnesses
-- exist.
example : ∃ Δ : Set (Language.empty.Formula (WitnessVar Language.empty Empty 0)),
    IsHenkin ∅ Δ :=
  (exists_isHenkin (T := ∅) (Γ := (∅ : Set Language.empty.Sentence))
    (consistent_of_model _ Unit)).imp fun _ h => h.1

-- The theory of dense linear orders is a complete theory to which the decidability result applies.
example : Consistent Language.order.dlo ∧ Language.order.dlo.Finite :=
  ⟨(isComplete_iff.1 dlo_isComplete).1, finite_dlo⟩

-- The language can be as large as one likes. Here it has a constant for every real number, and the
-- axioms say that they are different.
example (T : (Language.empty[[ℝ]]).Theory) : Consistent T ↔ T.IsSatisfiable :=
  consistent_iff_isSatisfiable

/-! ## Rules and words -/

/-- The rules "0 is derivable" and "if `n` is derivable, then so is `n + 2`". -/
def evenRule (k : ℕ) : Option (ℕ × List ℕ) :=
  if k = 0 then some (0, []) else some (k + 1, [k - 1])

example : Closure evenRule 4 ∧ ¬ Closure evenRule 3 := by
  have key : ∀ {x}, Closure evenRule x → x % 2 = 0 := by
    intro x h
    induction h with
    | @intro k x ps h _ ih =>
      unfold evenRule at h
      split_ifs at h with hk
      · cases h; rfl
      · cases h
        have := ih _ (List.mem_singleton_self _)
        omega
  have h0 : Closure evenRule 0 := .intro (k := 0) rfl (by simp)
  have h2 : Closure evenRule 2 := .intro (k := 1) rfl (by simpa using h0)
  exact ⟨.intro (k := 3) rfl (by simpa using h2), fun h => by simpa using key h⟩

-- The word of `∀ x, x = x` in prefix notation.
example : code (∀' ((&0).bdEqual &0) : Language.empty.Sentence) =
    [.all, .eq, .bvar 0, .bvar 0] := rfl

-- The machine wants an exact number of variables in scope, and no rest.
example : parse (L := Language.empty) [.all, .eq, .bvar 0, .bvar 0] = some [(false, 0)] := by
  decide
example : parse (L := Language.empty) [.eq, .bvar 0, .bvar 3] = some [(false, 4)] := by decide
example : parse (L := Language.empty) [.eq, .bvar 0] = none := by decide
example : parse (L := Language.empty) [.bot, .bot] = some [(false, 0), (false, 0)] := by decide
example : parse (L := Language.empty) [.imp, .bot, .bvar 0] = none := by decide

/-! ## The compactness theorem here does not use ultraproducts -/

open Lean Elab Command

/-- All constants that a declaration depends on, directly or not. -/
partial def dependencies (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | c :: todo =>
    if seen.contains c then dependencies env todo seen
    else match env.find? c with
      | none => dependencies env todo (seen.insert c)
      | some info =>
        let used := info.type.getUsedConstants ++
          ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
        dependencies env (used.toList ++ todo) (seen.insert c)

run_cmd do
  let env ← getEnv
  let ultra := ``FirstOrder.Language.Ultraproduct.sentence_realize
  -- Mathlib's proof of the compactness theorem uses Łoś's theorem, which shows that the test works.
  unless (dependencies env [``Theory.isSatisfiable_iff_isFinitelySatisfiable]).contains ultra do
    throwError "the test does not find the ultraproducts in Mathlib's proof"
  for thm in [``FirstOrderCompleteness.isSatisfiable_iff_isFinitelySatisfiable,
      ``provable_iff_models, ``models_iff_exists_finset, ``rePred_models] do
    if (dependencies env [thm]).contains ultra then
      throwError "{thm} depends on ultraproducts"

end FirstOrderCompleteness.Sanity
