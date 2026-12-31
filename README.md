# first-order-completeness

[![CI](https://github.com/moenarch-research/first-order-completeness/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/first-order-completeness/actions/workflows/ci.yml)

A deductive system for Mathlib's first-order formulas, with Gödel's completeness theorem and the enumerability of theorems, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/first-order-completeness/)** · [all definitions and theorems](https://moenarch-research.github.io/first-order-completeness/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`FirstOrderCompleteness.Substitution`](FirstOrderCompleteness/Substitution.lean) | substitution of terms for free and bound variables in Mathlib's `BoundedFormula`, with the laws of composition and the substitution lemma for truth |
| [`FirstOrderCompleteness.Calculus`](FirstOrderCompleteness/Calculus.lean) | natural deduction `Derives T Γ φ` and provability `T ⊢ᵇ φ`; finitely many axioms are enough; deduction theorem, generalisation, substitution, equality |
| [`FirstOrderCompleteness.Soundness`](FirstOrderCompleteness/Soundness.lean) | what is derivable is true in all models; a model shows that a sentence is not provable |
| [`FirstOrderCompleteness.Henkin`](FirstOrderCompleteness/Henkin.lean) | Lindenbaum's lemma, witnesses, the term model and the truth lemma |
| [`FirstOrderCompleteness.Completeness`](FirstOrderCompleteness/Completeness.lean) | the completeness theorem, consistency and satisfiability, compactness, a bound for the cardinality of a model |
| [`FirstOrderCompleteness.Enumeration`](FirstOrderCompleteness/Enumeration.lean) | what can be derived with primitive recursive rules is recursively enumerable |
| [`FirstOrderCompleteness.Coding`](FirstOrderCompleteness/Coding.lean) | formulas as words in prefix notation; substitution as an operation on words |
| [`FirstOrderCompleteness.Parsing`](FirstOrderCompleteness/Parsing.lean) | a primitive recursive machine that recognises the words of formulas; the coding of formulas by numbers |
| [`FirstOrderCompleteness.Effective`](FirstOrderCompleteness/Effective.lean) | the theorems of a recursively enumerable theory are recursively enumerable; if the theory is complete, they are decidable |
| [`FirstOrderCompleteness.Order`](FirstOrderCompleteness/Order.lean) | the theory of dense linear orders without endpoints is decidable |

For example:

```lean
theorem provable_iff_models {φ : L.BoundedFormula α n} : T ⊢ᵇ φ ↔ T ⊨ᵇ φ

theorem consistent_iff_isSatisfiable : Consistent T ↔ T.IsSatisfiable

theorem rePred_models (hT : REPred (· ∈ T)) : REPred fun φ : L.Sentence => T ⊨ᵇ φ

theorem computablePred_models_of_isComplete (hT : REPred (· ∈ T)) (hc : T.IsComplete) :
    ComputablePred fun φ : L.Sentence => T ⊨ᵇ φ
```

Here `T ⊨ᵇ φ` and `T.IsSatisfiable` are Mathlib's notions. The first two theorems hold for languages of any cardinality. The proof of compactness goes through derivations and uses no ultraproducts.

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "FirstOrderCompleteness"
git = "https://github.com/moenarch-research/first-order-completeness"
rev = "v0.1.0"
```

Then `import FirstOrderCompleteness`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

* The rules are those for falsity, implication, the universal quantifier and equality. Mathlib defines the other connectives by these, and their rules are derived.
* Only structures that are not empty count, as in Mathlib's `T ⊨ᵇ φ` and `T.IsSatisfiable`. The rule `Derives.fresh` takes account of this: a variable that does not occur may be dropped.
* The part on computability is about formulas without free variables in the sense of Mathlib, `L.BoundedFormula Empty n`. The symbols of the language have codes, and the arity of a symbol must be computable from its code by a primitive recursive function (`EffectiveLanguage`). Every language with finitely many symbols has this property.
* The coding of formulas uses the axiom of choice, so it is not a program that can be run. `primrec_iff_code` says what it means: a function to formulas is primitive recursive iff the words of its values are given by a primitive recursive function. The results on decidability say that an algorithm exists. They do not give one that can be run.
* The library has no normalisation of derivations, no interpolation and no incompleteness theorems.

## Related work

* Mathlib (v4.37.1) has the syntax and the models used here, and the compactness theorem, proved with ultraproducts. It has no calculus for first-order formulas and no completeness theorem.
* [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) proves completeness, cut elimination and incompleteness theorems in Lean 4, for its own syntax of first-order logic.
* [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) has a sequent calculus with equality for Mathlib's syntax, with soundness, completeness for arbitrary languages and cut elimination.
* [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) has a Hilbert calculus for Mathlib's syntax, with soundness and completeness.
* [Flypitch](https://github.com/flypitch/flypitch) by J. M. Han and F. van Doorn proves completeness in Lean 3 on the way to the independence of the continuum hypothesis. [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool) has a port to Lean 4.
* [moenarch-research/computable-inquiry](https://github.com/moenarch-research/computable-inquiry) proves for abstract formal systems with a computable proof test that a consistent and complete system is decidable. [moenarch-research/finite-axiomatizability](https://github.com/moenarch-research/finite-axiomatizability) is about independence and finite axiomatisability in model theory.

This library uses natural deduction for Mathlib's syntax, and it connects the completeness theorem with Mathlib's theory of computability.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

Some tests compare the machine that recognises the words of formulas with a list of all formulas, for all words with at most five letters over a small language. These tests use `#guard`: the results are computed by Lean's evaluator and not checked by its kernel.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* D. van Dalen, *Logic and Structure*, 5th edition, Springer, 2013
* K. Gödel, *Die Vollständigkeit der Axiome des logischen Funktionenkalküls*, Monatshefte für Mathematik und Physik 37 (1930), 349–360
* L. Henkin, *The completeness of the first-order functional calculus*, Journal of Symbolic Logic 14 (1949), 159–166

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
