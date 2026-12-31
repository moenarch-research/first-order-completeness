/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FirstOrderCompleteness
import Mathlib.ModelTheory.Graph

/-!
# Everybody likes somebody

Here are two sentences about a group of people.

* Somebody is liked by everybody.
* Everybody likes somebody.

The second follows from the first: if all like Ann, then each of them likes somebody, namely Ann.
The first does not follow from the second. Perhaps Ann and Ben like only each other.

What does “follows” mean here? There are two answers. The first is about truth: in **every**
possible group in which the one sentence is true, the other is true as well. But there are
infinitely many possible groups, and nobody can go through them. The second is about proof: there is
a finite text that leads from the one sentence to the other by fixed rules. Do the two answers
agree? In 1929 Kurt Gödel showed that they do, for sentences built from “for all”, “there is”,
“not”, “if”, “and”, “or” and “equals”. This is the **completeness theorem**.
-/

namespace FirstOrderCompletenessTest.Tour

open FirstOrder FirstOrder.Language Set FirstOrderCompleteness

/-!
# Two sentences and two pictures

Mathlib, the mathematical library of Lean, has such **first-order** sentences. A **language** says
which symbols they may use. We need one symbol, a relation between two people, and borrow Mathlib’s
language of graphs, which has the relation `adj`. The quantifiers `∀'` and `∃'` have no names for
their variables. The variables are numbered from the outside: `&0` belongs to the first quantifier
and `&1` to the second.
-/

/-- The language with one relation. -/
abbrev L : Language := Language.graph

/-- `x` likes `y`. -/
abbrev likes {n : ℕ} (x y : L.Term (Empty ⊕ Fin n)) : L.BoundedFormula Empty n :=
  adj.boundedFormula₂ x y

/-- Somebody is liked by everybody. -/
def star : L.Sentence := ∃' ∀' likes (&1) &0

/-- Everybody likes somebody. -/
def friendly : L.Sentence := ∀' ∃' likes (&0) &1

/-!
![Left, Ann and Ben like each other; right, both like Ann](docs/two.svg)

A **structure** is a non-empty set with a meaning for each symbol, such as the two groups in the
picture. In the group on the left everybody likes somebody, but nobody is liked by all. `M ⊨ φ` says
that the sentence `φ` is true in the structure `M`.
-/

/-- The group on the left: each of the two likes the other. Ann is `true` and Ben is `false`. -/
local instance pair : L.Structure Bool where
  RelMap | .adj => fun x => x 0 ≠ x 1

example : Bool ⊨ friendly ∧ ¬ Bool ⊨ star := by
  constructor <;>
    simp [friendly, star, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_rel₂, Structure.RelMap, Fin.snoc]

/-!
# A proof is a finite text

`Derives T Γ φ` says that there is a derivation of `φ` from the axioms in the set `T` and the
assumptions in `Γ`. The rules are those of **natural deduction**. For “for all” there are two.

* If something has been proved of `x`, and no assumption speaks of `x`, then it holds for all.
* What holds for all holds for each single thing.

There are also rules for “if”, for proof by contradiction and for equality. The other connectives
are defined by these, and their rules are proved. `T ⊢ᵇ φ` says that `φ` can be derived from `T`
without assumptions. Here is the derivation of the second sentence from the first. No axiom is used,
which is what the empty set `∅` says.
-/

example : (∅ : L.Theory) ⊢ᵇ (star ⟹ friendly : L.Sentence) := by
  -- assume `star`, and take any person `&0`
  refine .impI (.allI ?_)
  rw [image_insert_eq, image_empty]
  -- let `&1` be liked by everybody
  refine .exE (.hyp (mem_insert ..)) ?_
  -- then `&0` likes `&1`, so there is somebody whom `&0` likes
  have h := Derives.allE (T := (∅ : L.Theory)) (φ := likes (n := 3) (&2) &1)
    (.hyp (mem_insert _ {lift (lift star)})) (&0)
  refine .exI (&1) ?_
  simpa [inst, up_inr, single_inr] using h

/-!
# One picture is enough to refute

Every rule leads from truths to truths. So what is provable is true in all structures in which the
axioms are true. This half of the theorem is called **soundness**. It gives a way to show that
something cannot be proved: find one structure in which it is false. For the other direction between
our sentences the group of Ann and Ben will do.
-/

example : ¬ (∅ : L.Theory) ⊢ᵇ (friendly ⟹ star : L.Sentence) :=
  not_provable_of_model Bool (by
    simp [friendly, star, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_rel₂, Structure.RelMap, Fin.snoc])

/-!
# No rule is missing

Could there be a sentence that is true in all groups, but for which the rules give no proof? Then
one would have to add a rule. Gödel’s theorem says that this never happens. `T ⊨ᵇ φ` is Mathlib’s
way to say that `φ` is true in all structures in which the axioms `T` are true. The theorem holds
for all languages, with any number of symbols, and for any set of axioms, finite or infinite.
-/

example {L : Language} (T : L.Theory) (φ : L.Sentence) : T ⊢ᵇ φ ↔ T ⊨ᵇ φ :=
  provable_iff_models

/-!
The proof is Henkin’s. If `φ` cannot be derived, then one builds a structure in which the axioms are
true and `φ` is false. It is made of the terms of the language, with new variables as names for the
things that have to exist. Terms that are provably equal count as one thing.

The theorem can save work. To show that there is a derivation, one may argue about structures as one
likes. An example is the **drinker paradox**: in every bar there is somebody such that, if this
person drinks, everybody drinks. If all drink, take anybody. If not, take somebody who does not
drink. We read “`x` likes `x`” as “`x` drinks”.
-/

/-- Somebody is such that, if they drink, everybody drinks. -/
def drinker : L.Sentence := ∃' (likes (&0) &0 ⟹ ∀' likes (&1) &1)

example : (∅ : L.Theory) ⊢ᵇ drinker := by
  rw [provable_iff_models, Theory.models_sentence_iff]
  intro M
  let drinks (x : M) : Prop := Structure.RelMap (L := L) adj ![x, x]
  have key : ∃ x : M, drinks x → ∀ y, drinks y := by
    by_cases h : ∀ y, drinks y
    · exact ⟨Classical.arbitrary M, fun _ => h⟩
    · obtain ⟨x, hx⟩ := not_forall.1 h
      exact ⟨x, fun h => absurd h hx⟩
  simpa [drinker, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_rel₂, Fin.snoc] using key

/-!
In an empty bar the sentence is false, for there is nobody in it. As in most books, `T ⊨ᵇ φ` speaks
only of structures that are not empty. The calculus has a rule for this, `Derives.fresh`: a variable
that occurs neither in the assumptions nor in the conclusion may be dropped. So the calculus proves
that there is something.
-/

example : (∅ : L.Theory) ⊢ᵇ (∃' ((&0).bdEqual &0) : L.Sentence) :=
  .fresh (.exI (&0) (by simpa [inst] using! Derives.eqI (&0)))

/-!
# Infinity cannot be said in one sentence

A derivation is finite, so it uses only finitely many axioms. By the completeness theorem the same
holds for truth. If `φ` is true in all structures in which the axioms `T` are true, then finitely
many of the axioms are enough. This is the **compactness theorem**. Mathlib proves it in another
way, with ultraproducts.
-/

example {L : Language} {T : L.Theory} {φ : L.Sentence} (h : T ⊨ᵇ φ) :
    ∃ T₀ : Finset L.Sentence, (T₀ : L.Theory) ⊆ T ∧ (T₀ : L.Theory) ⊨ᵇ φ :=
  models_iff_exists_finset.1 h

/-!
This says something about infinity. For every number `n` there is a sentence “there are at least `n`
things”. A structure in which all of them are true is infinite. Now let `φ` be any sentence that is
true in all infinite structures. It follows from finitely many of those sentences. So it is true in
all finite structures as well that are large enough. In particular, no single sentence is true
exactly in the infinite structures.
-/

example {L : Language} {φ : L.Sentence} (h : L.infiniteTheory ⊨ᵇ φ) :
    ∃ N : ℕ, ∀ (M : Type) [L.Structure M] [Nonempty M] [Fintype M],
      N ≤ Fintype.card M → M ⊨ φ := by
  obtain ⟨T₀, hT₀, h⟩ := models_iff_exists_finset.1 h
  choose! size hsize using hT₀
  refine ⟨T₀.sup size, fun M _ _ _ hM => ?_⟩
  have : M ⊨ (T₀ : L.Theory) := ⟨fun ψ hψ => by
    rw [← hsize hψ, Sentence.realize_cardGe, Cardinal.mk_fintype]
    exact_mod_cast (Finset.le_sup hψ).trans hM⟩
  exact h.realize_sentence M

/-!
# A list of all theorems

Derivations are texts, so a machine can write them all down, one after the other, and with them all
theorems. A set that can be listed in this way is called **recursively enumerable**, `REPred` in
Mathlib. By the completeness theorem the sentences that are true in all structures can be listed
too, although each of them speaks about infinitely many structures. The axioms must be such that
they can be listed.
-/

example {L : Language} [Primcodable (Σ n, L.Functions n)]
    [Primcodable (Σ n, L.Relations n)] [EffectiveLanguage L] {T : L.Theory} (hT : REPred (· ∈ T)) :
    REPred fun φ : L.Sentence => T ⊨ᵇ φ :=
  rePred_models hT

/-!
The conditions in square brackets say that the symbols of the language are numbered, and that the
number of places of a symbol can be computed from its number. Every language with finitely many
symbols has such a numbering.

A list does not tell us what is **not** on it. If a sentence has not appeared so far, it may still
come. But suppose that the axioms are **complete**: for every sentence either it or its negation
follows, and not both. Then one waits until one of the two appears, and the question is decided. An
example are the axioms for dense linear orders without endpoints: between any two points there is
another, and there is no first and no last point. These axioms are complete, and the fractions
satisfy them. So there is an algorithm which decides every first-order sentence about the order of
the fractions.
-/

example :
    letI := orderStructure ℚ
    ComputablePred fun φ : Language.order.Sentence => ℚ ⊨ φ :=
  computablePred_realize_order ℚ

/-!
`ComputablePred` says that an algorithm exists. The library does not contain one that can be run.
For the sentences that are true in all structures of a language there is in general no such
algorithm. This was shown by Church and Turing in 1936, and it is not proved in this library. The
same goes for Gödel’s other famous theorems, on the incompleteness of arithmetic. They do not
contradict this one: the calculus misses nothing that follows from the axioms, but the axioms may
leave a question open.
-/

/-- Whether everybody likes somebody is left open if there are no axioms. -/
example : ¬ (∅ : L.Theory) ⊢ᵇ friendly.not :=
  not_provable_of_model Bool (by
    simp [friendly, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_rel₂, Structure.RelMap, Fin.snoc])

end FirstOrderCompletenessTest.Tour
