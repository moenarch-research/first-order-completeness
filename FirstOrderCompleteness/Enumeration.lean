/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Set.Finite.Basic

/-!
# Inductive definitions with an enumerated list of rules

This file is about computability alone. A rule has finitely many premises and one conclusion. If the
rules are given by a primitive recursive function on `ℕ`, then what can be derived with them is
recursively enumerable. A derivation is searched for in the form of a list of rules: they are
applied one after the other to a growing list of what has been derived.

* `Closure rule x`: `x` can be derived with the rules `rule k`.
* `run rule l`: what the list `l` of rules derives.
* `rePred_closure`: the derivable objects are recursively enumerable.
* `exists_enum`: a recursively enumerable predicate is enumerated by a primitive recursive function.
* `rePred_of_finite`: a finite set is recursively enumerable.
-/

@[expose] public section

namespace FirstOrderCompleteness

variable {X : Type*}

/-! ### Closure under rules -/

/-- What can be derived with the rules `rule k`. A rule is a pair of a conclusion and a list of
premises. For some numbers there may be no rule. -/
inductive Closure (rule : ℕ → Option (X × List X)) : X → Prop
  /-- the application of a rule -/
  | intro {k : ℕ} {x : X} {ps : List X} (h : rule k = some (x, ps))
      (hps : ∀ y ∈ ps, Closure rule y) : Closure rule x

variable [DecidableEq X] {rule : ℕ → Option (X × List X)}

/-- One step: a rule is applied if all its premises are in the list `s`. -/
def step (rule : ℕ → Option (X × List X)) (s : List X) (k : ℕ) : List X :=
  (rule k).elim s fun r => if ∀ y ∈ r.2, y ∈ s then r.1 :: s else s

/-- The result of a list of rules, applied one after the other. -/
def run (rule : ℕ → Option (X × List X)) (l : List ℕ) : List X :=
  l.foldl (step rule) []

theorem subset_foldl_step (l : List ℕ) (s : List X) : s ⊆ l.foldl (step rule) s := by
  induction l generalizing s with
  | nil => exact List.Subset.refl s
  | cons k l ih =>
    refine List.Subset.trans ?_ (ih _)
    unfold step
    rcases rule k with _ | r
    · exact List.Subset.refl s
    · simp only [Option.elim]
      split_ifs
      exacts [List.subset_cons_self .., List.Subset.refl s]

theorem foldl_step_mono (l : List ℕ) {s s' : List X} (h : s ⊆ s') :
    l.foldl (step rule) s ⊆ l.foldl (step rule) s' := by
  induction l generalizing s s' with
  | nil => exact h
  | cons k l ih =>
    refine ih ?_
    unfold step
    rcases rule k with _ | r
    · exact h
    · simp only [Option.elim]
      split_ifs with h₁ h₂
      · exact List.cons_subset_cons _ h
      · exact absurd (fun y hy => h (h₁ y hy)) h₂
      · exact fun y hy => List.mem_cons_of_mem _ (h hy)
      · exact h

/-- What the rules generate is what some finite list of rules produces. -/
theorem closure_iff_exists_run {x : X} : Closure rule x ↔ ∃ l, x ∈ run rule l := by
  constructor
  · intro h
    induction h with
    | @intro k x ps h _ ih =>
      have key : ∀ qs ⊆ ps, ∃ l, ∀ y ∈ qs, y ∈ run rule l := by
        intro qs
        induction qs with
        | nil => exact fun _ => ⟨[], by simp⟩
        | cons q qs ihq =>
          intro hq
          obtain ⟨l, hl⟩ := ih q (hq (List.mem_cons_self ..))
          obtain ⟨l', hl'⟩ := ihq fun y hy => hq (List.mem_cons_of_mem _ hy)
          refine ⟨l ++ l', fun y hy => ?_⟩
          rw [run, List.foldl_append]
          rcases List.mem_cons.1 hy with rfl | hy
          · exact subset_foldl_step _ _ hl
          · exact foldl_step_mono _ (List.nil_subset _) (hl' y hy)
      obtain ⟨l, hl⟩ := key ps (List.Subset.refl _)
      refine ⟨l ++ [k], ?_⟩
      have : run rule (l ++ [k]) = x :: run rule l := by
        rw [run, List.foldl_append, List.foldl_cons, List.foldl_nil, step, h]
        exact ite_eq_left hl
      exact this ▸ List.mem_cons_self ..
  · rintro ⟨l, h⟩
    suffices key : ∀ (l : List ℕ) (s : List X), (∀ y ∈ s, Closure rule y) →
        ∀ y ∈ l.foldl (step rule) s, Closure rule y from key l [] (by simp) x h
    intro l
    induction l with
    | nil => exact fun s hs => hs
    | cons k l ih =>
      refine fun s hs => ih _ ?_
      unfold step
      rcases hr : rule k with _ | ⟨x, ps⟩
      · exact hs
      · simp only [Option.elim]
        split_ifs with hp
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          exacts [.intro hr fun z hz => hs z (hp z hz), hs y hy]
        · exact hs

/-! ### Computability -/

/-- If `p` is decidable by a computable function, then `∃ n, p x n` is recursively enumerable. -/
theorem rePred_exists {Y : Type*} [Primcodable Y] {p : Y → ℕ → Bool} (hp : Computable₂ p) :
    REPred fun x => ∃ n, p x n = true := by
  refine (Partrec.rfind (p := fun x => (p x : ℕ →. Bool)) hp.partrec₂).dom_re.of_eq fun x => ?_
  simp [Nat.rfind_dom]

/-- The preimage of a recursively enumerable predicate under a computable function is recursively
enumerable. -/
theorem rePred_comp {Y Z : Type*} [Primcodable Y] [Primcodable Z] {p : Z → Prop} (hp : REPred p)
    {f : Y → Z} (hf : Computable f) : REPred fun y => p (f y) :=
  Partrec.comp hp hf

variable [Primcodable X]

omit [DecidableEq X] in
private theorem primrec_mem : PrimrecRel fun (y : X) (s : List X) => y ∈ s :=
  (PrimrecRel.exists_mem_list Primrec.eq).swap.of_eq fun a b => by simp

theorem primrec_step (h : Primrec rule) : Primrec₂ (step rule) := by
  have hall : PrimrecPred fun a : (List X × ℕ) × (X × List X) => ∀ y ∈ a.2.2, y ∈ a.1.1 :=
    (PrimrecRel.forall_mem_list primrec_mem).comp (Primrec.snd.comp .snd) (Primrec.fst.comp .fst)
  refine (Primrec.option_casesOn (h.comp .snd) .fst (o := fun a : List X × ℕ => rule a.2)
    (f := fun a => a.1) (g := fun a r => if ∀ y ∈ r.2, y ∈ a.1 then r.1 :: a.1 else a.1)
    (.mk (Primrec.ite hall
      (Primrec.list_cons.comp (Primrec.fst.comp .snd) (Primrec.fst.comp .fst))
      (Primrec.fst.comp .fst)))).of_eq fun a => ?_
  rcases h : rule a.2 with _ | r <;> simp [step, h]

omit [DecidableEq X] in
/-- **What can be derived with an enumerated list of rules is recursively enumerable.** -/
theorem rePred_closure (h : Primrec rule) : REPred (Closure rule) := by
  classical
  have hrun : Primrec (run rule) :=
    Primrec.list_foldl (h := fun _ p => step rule p.1 p.2) .id (.const [])
      (.mk ((primrec_step h).comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)))
  have hp : Primrec₂ fun (x : X) (n : ℕ) => decide (x ∈ run rule (Denumerable.ofNat (List ℕ) n)) :=
    .mk (primrec_mem.comp .fst (hrun.comp ((Primrec.ofNat _).comp .snd))).decide
  refine (rePred_exists hp.to_comp).of_eq fun x => ?_
  rw [closure_iff_exists_run]
  refine ⟨fun ⟨n, h⟩ => ⟨_, by simpa using h⟩, fun ⟨l, h⟩ => ⟨Encodable.encode l, by simpa using h⟩⟩

omit [DecidableEq X] in
/-- A recursively enumerable predicate is enumerated by a primitive recursive function. -/
theorem exists_enum {p : X → Prop} (hp : REPred p) :
    ∃ g : ℕ → Option X, Primrec g ∧ ∀ x, p x ↔ ∃ k, g k = some x := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hp
  let g (k : ℕ) : Option X :=
    (Nat.Partrec.Code.evaln k.unpair.1 c k.unpair.2).bind fun _ => Encodable.decode₂ X k.unpair.2
  refine ⟨g, ?_, fun x => ?_⟩
  · exact Primrec.option_bind
      (Nat.Partrec.Code.primrec_evaln.comp (((Primrec.fst.comp .unpair).pair (.const c)).pair
        (Primrec.snd.comp .unpair)))
      (.mk (Primrec.decode₂.comp (Primrec.snd.comp (Primrec.unpair.comp .fst))))
  · have hx : p x ↔ ∃ m, m ∈ c.eval (Encodable.encode x) := by
      rw [hc]; simp
    simp only [hx, Nat.Partrec.Code.evaln_complete, g, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨m, k, h⟩
      exact ⟨Nat.pair k (Encodable.encode x), m, by simpa using h,
        by simp⟩
    · rintro ⟨k, m, h, hk⟩
      rw [Encodable.mem_decode₂.1 hk]
      exact ⟨m, k.unpair.1, h⟩

omit [DecidableEq X] in
/-- A finite set is recursively enumerable. -/
theorem rePred_of_finite {s : Set X} (hs : s.Finite) : REPred (· ∈ s) := by
  classical
  refine ((primrec_mem.comp .id (.const hs.toFinset.toList)).computablePred.to_re).of_eq ?_
  simp

end FirstOrderCompleteness
