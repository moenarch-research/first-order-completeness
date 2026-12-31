/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FirstOrderCompleteness.Coding
public import Mathlib.Tactic.FinCases

/-!
# Recognition of formulas

A machine with a stack decides whether a word is the word of a formula. It reads the word from the
right to the left. An entry of the stack stands for a term or a formula that has been read. It says
which of the two it is, and how many variables have to be in scope for it.

* `parse`: the stack after a word has been read.
* `WellFormed n l`: the machine accepts `l` as a formula with `n` variables in scope.
* `wellFormed_iff`: this is so iff `l` is the word of a formula.
* `WellFormedTerm n l`, `wellFormedTerm_iff`: the same for terms.
* `primrecRel_wellFormed`: the machine is primitive recursive.
* `primcodableFormula`: the coding of formulas by numbers for Mathlib's theory of computability.
* `primrec_iff_code`: a function with formulas as values is primitive recursive iff the words of its
  values are.
-/

@[expose] public section

universe u v

namespace FirstOrderCompleteness

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {n m : ℕ}

/-! ### The machine -/

/-- What a token does: it takes `arity` entries of the kind `arg` from the stack, `true` for terms
and `false` for formulas, and puts one of the kind `res` on it. The new entry needs `base`
variables, and as many as the old entries, but `binds` fewer. -/
structure Action where
  /-- the kind of the entries that are taken -/
  arg : Bool
  /-- the number of the entries that are taken -/
  arity : ℕ
  /-- the kind of the new entry -/
  res : Bool
  /-- a lower bound for the number of variables, before `binds` is subtracted -/
  base : ℕ
  /-- the number of variables that the token binds -/
  binds : ℕ

/-- The action of a token. -/
def action : Token L → Action
  | .inl i => ⟨true, 0, true, i + 1, 0⟩
  | .inr (.inl f) => ⟨true, f.1, true, 0, 0⟩
  | .inr (.inr (.inl R)) => ⟨true, R.1, false, 0, 0⟩
  | .inr (.inr (.inr c)) =>
    if c = 0 then ⟨true, 0, false, 0, 0⟩ else if c = 1 then ⟨true, 2, false, 0, 0⟩
    else if c = 2 then ⟨false, 2, false, 0, 0⟩ else ⟨false, 1, false, 0, 1⟩

/-- The largest second component in a list of entries. -/
def maxNeed (s : List (Bool × ℕ)) : ℕ :=
  s.foldr (fun x k => max x.2 k) 0

/-- The new stack after an action. There is none if the stack does not have the right entries. -/
def push (a : Action) (s : List (Bool × ℕ)) : Option (List (Bool × ℕ)) :=
  if a.arity ≤ s.length ∧ ∀ x ∈ s.take a.arity, x.1 = a.arg then
    some ((a.res, max a.base (maxNeed (s.take a.arity)) - a.binds) :: s.drop a.arity)
  else none

/-- The stack after a word has been read from the right. -/
def parse (l : List (Token L)) : Option (List (Bool × ℕ)) :=
  l.foldr (fun x s => s.bind (push (action x))) (some [])

/-- The machine accepts the word `l` as a formula with `n` variables in scope: in the end the stack
has one entry, for a formula that needs at most `n` variables. -/
def WellFormed (n : ℕ) (l : List (Token L)) : Prop :=
  ∃ k ≤ n, parse l = some [(false, k)]

/-- The machine accepts the word `l` as a term with `n` variables in scope. -/
def WellFormedTerm (n : ℕ) (l : List (Token L)) : Prop :=
  ∃ k ≤ n, parse l = some [(true, k)]

/-! ### Words of formulas are accepted -/

theorem maxNeed_le {s : List (Bool × ℕ)} {k : ℕ} : maxNeed s ≤ k ↔ ∀ x ∈ s, x.2 ≤ k := by
  induction s with
  | nil => simp [maxNeed]
  | cons x s ih =>
    rw [List.forall_mem_cons, ← ih]
    exact max_le_iff

/-- The word `w` puts one entry of the kind `b` on the stack, and this needs at most `n`
variables. -/
private def Pushes (b : Bool) (n : ℕ) (w : List (Token L)) : Prop :=
  ∀ l s, parse l = some s → ∃ k ≤ n, parse (w ++ l) = some ((b, k) :: s)

private theorem pushes_flatten {b : Bool} {n : ℕ} {ws : List (List (Token L))}
    (h : ∀ w ∈ ws, Pushes b n w) {l : List (Token L)} {s : List (Bool × ℕ)}
    (hl : parse l = some s) : ∃ r : List (Bool × ℕ), r.length = ws.length ∧
      (∀ x ∈ r, x.1 = b ∧ x.2 ≤ n) ∧ parse (ws.flatten ++ l) = some (r ++ s) := by
  induction ws with
  | nil => exact ⟨[], rfl, by simp, by simpa using hl⟩
  | cons w ws ih =>
    obtain ⟨r, hr, hb, hp⟩ := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    obtain ⟨k, hk, hw⟩ := h w (List.mem_cons_self ..) _ _ hp
    exact ⟨(b, k) :: r, by simp [hr], by simpa [hk] using hb, by simpa using hw⟩

/-- A token followed by the right number of arguments. -/
private theorem pushes_cons {x : Token L} {ws : List (List (Token L))}
    (ha : (action x).arity = ws.length) (hb : (action x).base ≤ n + (action x).binds)
    (h : ∀ w ∈ ws, Pushes (action x).arg (n + (action x).binds) w) :
    Pushes (action x).res n (x :: ws.flatten) := by
  intro l s hl
  obtain ⟨r, hr, hr', hp⟩ := pushes_flatten h hl
  refine ⟨max (action x).base (maxNeed r) - (action x).binds, ?_, ?_⟩
  · have := maxNeed_le.2 fun x hx => (hr' x hx).2
    omega
  · have : parse (x :: ws.flatten ++ l) = (parse (ws.flatten ++ l)).bind (push (action x)) := rfl
    rw [this, hp, Option.bind_some, push, ha, ← hr, List.take_left', List.drop_left']
    · exact ite_eq_left ⟨by simp, fun x hx => (hr' x hx).1⟩
    · rfl
    · rfl

private theorem pushes_termCode (t : L.Term (Empty ⊕ Fin n)) : Pushes true n (termCode t) := by
  induction t with
  | var x =>
    rcases x with a | i
    · exact a.elim
    · exact pushes_cons (x := .bvar i) (ws := []) rfl (by simp [action]; omega) (by simp)
  | func f ts ih =>
    refine pushes_cons (x := .fn f) (by simp [action]) (by simp [action]) fun w hw => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
    exact ih i

private theorem pushes_code (φ : L.BoundedFormula Empty n) : Pushes false n (code φ) := by
  induction φ with
  | falsum => exact pushes_cons (x := .bot) (ws := []) rfl (by simp [action]) (by simp)
  | equal s t =>
    simpa using! pushes_cons (x := .eq) (ws := [termCode s, termCode t]) rfl (by simp [action])
      (by simpa [action] using! ⟨pushes_termCode s, pushes_termCode t⟩)
  | rel R ts =>
    refine pushes_cons (x := .rl R) (by simp [action]) (by simp [action]) fun w hw => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
    exact pushes_termCode _
  | imp φ ψ ih ih' =>
    simpa using! pushes_cons (x := .imp) (ws := [code φ, code ψ]) rfl (by simp [action])
      (by simpa [action] using! ⟨ih, ih'⟩)
  | all φ ih =>
    simpa using! pushes_cons (x := .all) (ws := [code φ]) rfl (by simp [action])
      (by simpa [action] using! ih)

/-- The code of a formula is a well-formed word. -/
theorem wellFormed_code (φ : L.BoundedFormula Empty n) : WellFormed n (code φ) := by
  obtain ⟨k, hk, h⟩ := pushes_code φ [] [] rfl
  exact ⟨k, hk, by simpa using h⟩

/-! ### Accepted words are words of formulas -/

/-- What an entry of the stack says about the part of the word that it stands for. -/
private def Stands (x : Bool × ℕ) (w : List (Token L)) : Prop :=
  ∀ n, x.2 ≤ n → if x.1 then ∃ t : L.Term (Empty ⊕ Fin n), termCode t = w
    else ∃ φ : L.BoundedFormula Empty n, code φ = w

private theorem Stands.term {x : Bool × ℕ} {w : List (Token L)} (h : Stands x w) (hx : x.1 = true)
    {n : ℕ} (hn : x.2 ≤ n) : ∃ t : L.Term (Empty ⊕ Fin n), termCode t = w := by
  have := h n hn
  rwa [hx] at this

private theorem Stands.formula {x : Bool × ℕ} {w : List (Token L)} (h : Stands x w)
    (hx : x.1 = false) {n : ℕ} (hn : x.2 ≤ n) :
    ∃ φ : L.BoundedFormula Empty n, code φ = w := by
  have := h n hn
  rw [hx] at this
  simpa using this

private theorem stands_terms {r : List (Bool × ℕ)} {ws : List (List (Token L))}
    (h : List.Forall₂ Stands r ws) (hr : ∀ x ∈ r, x.1 = true) {n : ℕ} (hn : maxNeed r ≤ n) :
    ∃ ts : Fin r.length → L.Term (Empty ⊕ Fin n),
      (List.ofFn fun i => termCode (ts i)).flatten = ws.flatten := by
  induction h with
  | nil => exact ⟨Fin.elim0, rfl⟩
  | @cons x w r ws hx _ ih =>
    rw [maxNeed_le] at hn
    obtain ⟨ts, hts⟩ := ih (fun y hy => hr y (List.mem_cons_of_mem _ hy))
      (maxNeed_le.2 fun y hy => hn y (List.mem_cons_of_mem _ hy))
    obtain ⟨t, rfl⟩ := hx.term (hr x (List.mem_cons_self ..)) (hn x (List.mem_cons_self ..))
    exact ⟨Fin.cons t ts, by simp [List.ofFn_succ, hts]⟩

private theorem stands_push {x : Token L} {r : List (Bool × ℕ)} {ws : List (List (Token L))}
    (h : List.Forall₂ Stands r ws) (ha : (action x).arity = r.length)
    (hr : ∀ y ∈ r, y.1 = (action x).arg) :
    Stands ((action x).res, max (action x).base (maxNeed r) - (action x).binds)
      (x :: ws.flatten) := by
  intro n hn
  simp only at hn
  rcases x with i | f | R | c
  · obtain rfl : r = [] := List.eq_nil_of_length_eq_zero ha.symm
    cases h
    exact ⟨.var (.inr ⟨i, by simp [action] at hn; omega⟩), rfl⟩
  · obtain ⟨k, f⟩ := f
    obtain rfl : k = r.length := ha
    obtain ⟨ts, hts⟩ := stands_terms h hr (n := n) (by simpa [action] using hn)
    exact ⟨.func f ts, by rw [termCode, hts]⟩
  · obtain ⟨k, R⟩ := R
    obtain rfl : k = r.length := ha
    obtain ⟨ts, hts⟩ := stands_terms h hr (n := n) (by simpa [action] using hn)
    exact ⟨.rel R ts, by rw [code, hts]⟩
  · fin_cases c
    · obtain rfl : r = [] := List.eq_nil_of_length_eq_zero ha.symm
      cases h
      exact ⟨.falsum, rfl⟩
    · obtain ⟨y, z, rfl⟩ := List.length_eq_two.1 ha.symm
      obtain _ | ⟨hy, _ | ⟨hz, ⟨⟩⟩⟩ := h
      have hn' := maxNeed_le.1 (show maxNeed [y, z] ≤ n by simpa [action] using hn)
      obtain ⟨s, rfl⟩ := hy.term (hr y (by simp)) (hn' y (by simp))
      obtain ⟨t, rfl⟩ := hz.term (hr z (by simp)) (hn' z (by simp))
      exact ⟨.equal s t, by simp [code]⟩
    · obtain ⟨y, z, rfl⟩ := List.length_eq_two.1 ha.symm
      obtain _ | ⟨hy, _ | ⟨hz, ⟨⟩⟩⟩ := h
      have hn' := maxNeed_le.1 (show maxNeed [y, z] ≤ n by simpa [action] using hn)
      obtain ⟨s, rfl⟩ := hy.formula (hr y (by simp)) (hn' y (by simp))
      obtain ⟨t, rfl⟩ := hz.formula (hr z (by simp)) (hn' z (by simp))
      exact ⟨.imp s t, by simp [code]⟩
    · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 ha.symm
      obtain _ | ⟨hy, ⟨⟩⟩ := h
      have hn' := maxNeed_le.1 (show maxNeed [y] ≤ n + 1 by simpa [action] using hn)
      obtain ⟨s, rfl⟩ := hy.formula (hr y (by simp)) (hn' y (by simp))
      exact ⟨.all s, by simp [code]⟩

private theorem stands_parse {l : List (Token L)} {s : List (Bool × ℕ)} (h : parse l = some s) :
    ∃ ws : List (List (Token L)), List.Forall₂ Stands s ws ∧ ws.flatten = l := by
  induction l generalizing s with
  | nil => cases h; exact ⟨[], .nil, rfl⟩
  | cons x l ih =>
    have e : parse (x :: l) = (parse l).bind (push (action x)) := rfl
    rw [e, Option.bind_eq_some_iff] at h
    obtain ⟨s', hs', h⟩ := h
    obtain ⟨ws, hws, rfl⟩ := ih hs'
    rw [push] at h
    split_ifs at h with hc
    cases h
    refine ⟨(x :: (ws.take (action x).arity).flatten) :: ws.drop (action x).arity,
      .cons (stands_push (List.forall₂_take _ hws) ?_ hc.2) (List.forall₂_drop _ hws), ?_⟩
    · simpa using hc.1
    · simp [← List.flatten_append]

/-- **The machine accepts exactly the words of formulas.** -/
theorem wellFormed_iff {l : List (Token L)} :
    WellFormed n l ↔ ∃ φ : L.BoundedFormula Empty n, code φ = l := by
  refine ⟨fun ⟨k, hk, h⟩ => ?_, fun ⟨φ, h⟩ => h ▸ wellFormed_code φ⟩
  obtain ⟨ws, h', rfl⟩ := stands_parse h
  cases h' with
  | cons h₁ h₂ =>
    cases h₂
    obtain ⟨φ, hφ⟩ := h₁.formula rfl hk
    exact ⟨φ, by simpa using hφ⟩

/-- The machine accepts exactly the words of terms. -/
theorem wellFormedTerm_iff {l : List (Token L)} :
    WellFormedTerm n l ↔ ∃ t : L.Term (Empty ⊕ Fin n), termCode t = l := by
  constructor
  · intro ⟨k, hk, h⟩
    obtain ⟨ws, h', rfl⟩ := stands_parse h
    cases h' with
    | cons h₁ h₂ =>
      cases h₂
      obtain ⟨t, ht⟩ := h₁.term rfl hk
      exact ⟨t, by simpa using ht⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨k, hk, h⟩ := pushes_termCode t [] [] rfl
    exact ⟨k, hk, by simpa using h⟩

/-! ### Computability -/

variable [Primcodable (Σ k, L.Functions k)] [Primcodable (Σ k, L.Relations k)]

omit [Primcodable (Σ k, L.Functions k)] [Primcodable (Σ k, L.Relations k)] in
theorem primrec_maxNeed : Primrec maxNeed :=
  Primrec.list_foldr (h := fun (_ : List (Bool × ℕ)) (p : (Bool × ℕ) × ℕ) => max p.1.2 p.2)
    .id (.const 0)
    (.mk (Primrec.nat_max.comp (Primrec.snd.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)))

/-- The action of a token as a function to a type that has a coding. -/
private def actionTuple (x : Token L) : Bool × ℕ × Bool × ℕ × ℕ :=
  ((action x).arg, (action x).arity, (action x).res, (action x).base, (action x).binds)

private theorem primrec_sum {X Y Z : Type*} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {f : X ⊕ Y → Z} (hl : Primrec fun x => f (.inl x)) (hr : Primrec fun y => f (.inr y)) :
    Primrec f :=
  (Primrec.sumCasesOn (g := fun _ x => f (.inl x)) (h := fun _ y => f (.inr y)) .id
    (.mk (hl.comp .snd)) (.mk (hr.comp .snd))).of_eq fun y => by rcases y with x | y <;> rfl

private theorem primrec_actionTuple [EffectiveLanguage L] :
    Primrec (actionTuple : Token L → _) := by
  have hf : Primrec fun f : Σ k, L.Functions k => (true, f.1, true, 0, 0) :=
    (Primrec.const _).pair (EffectiveLanguage.primrec_functions.pair (.const _))
  have hR : Primrec fun R : Σ k, L.Relations k => (true, R.1, false, 0, 0) :=
    (Primrec.const _).pair (EffectiveLanguage.primrec_relations.pair (.const _))
  have hi : Primrec fun i : ℕ => (true, 0, true, i + 1, 0) :=
    (Primrec.const _).pair ((Primrec.const _).pair ((Primrec.const _).pair
      (Primrec.succ.pair (.const _))))
  have hc : Primrec fun c : Fin 4 => actionTuple (L := L) (.inr (.inr (.inr c))) :=
    .dom_finite _
  exact primrec_sum hi (primrec_sum hf (primrec_sum hR hc))

private theorem primrec_push [EffectiveLanguage L] :
    Primrec₂ fun (x : Token L) (s : List (Bool × ℕ)) => push (action x) s := by
  have ha : Primrec fun p : Token L × List (Bool × ℕ) => actionTuple p.1 :=
    primrec_actionTuple.comp .fst
  have harg : Primrec fun p : Token L × List (Bool × ℕ) => (action p.1).arg := Primrec.fst.comp ha
  have h₁ := Primrec.snd.comp ha
  have har : Primrec fun p : Token L × List (Bool × ℕ) => (action p.1).arity := Primrec.fst.comp h₁
  have h₂ := Primrec.snd.comp h₁
  have hres : Primrec fun p : Token L × List (Bool × ℕ) => (action p.1).res := Primrec.fst.comp h₂
  have h₃ := Primrec.snd.comp h₂
  have hba : Primrec fun p : Token L × List (Bool × ℕ) => (action p.1).base := Primrec.fst.comp h₃
  have hbi : Primrec fun p : Token L × List (Bool × ℕ) => (action p.1).binds := Primrec.snd.comp h₃
  have ht : Primrec fun p : Token L × List (Bool × ℕ) => p.2.take (action p.1).arity :=
    Primrec.list_take.comp har .snd
  have hrel : PrimrecRel fun (x : Bool × ℕ) (b : Bool) => x.1 = b :=
    Primrec.eq.comp (Primrec.fst.comp .fst) .snd
  exact .mk (Primrec.ite
    ((Primrec.nat_le.comp har (Primrec.list_length.comp .snd)).and
      (hrel.forall_mem_list.comp ht harg))
    (Primrec.option_some.comp (Primrec.list_cons.comp
      (hres.pair (Primrec.nat_sub.comp (Primrec.nat_max.comp hba (primrec_maxNeed.comp ht)) hbi))
      (Primrec.list_drop.comp har .snd)))
    (.const none))

theorem primrec_parse [EffectiveLanguage L] : Primrec (parse : List (Token L) → _) :=
  Primrec.list_foldr (h := fun (_ : List (Token L)) (p : Token L × Option (List (Bool × ℕ))) =>
      p.2.bind (push (action p.1))) .id (.const _)
    (.mk (Primrec.option_bind (Primrec.snd.comp .snd)
      (.mk (primrec_push.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd))))

private theorem primrecRel_accepts [EffectiveLanguage L] (b : Bool) :
    PrimrecRel fun (n : ℕ) (l : List (Token L)) => ∃ k ≤ n, parse l = some [(b, k)] := by
  have hk : Primrec fun p : ℕ × List (Token L) => (((parse p.2).getD []).headI).2 :=
    Primrec.snd.comp (Primrec.list_headI.comp
      (Primrec.option_getD.comp (primrec_parse.comp .snd) (.const [])))
  refine PrimrecPred.of_eq (((Primrec.nat_le.comp hk .fst).and
    (Primrec.eq.comp (primrec_parse.comp .snd) (Primrec.option_some.comp (Primrec.list_cons.comp
      ((Primrec.const b).pair hk) (.const [])))))) fun p => ?_
  constructor
  · exact fun ⟨h, h'⟩ => ⟨_, h, h'⟩
  · rintro ⟨k, hk, h⟩
    simp [h, hk]

/-- **A primitive recursive function decides whether a word is the word of a formula.** -/
theorem primrecRel_wellFormed [EffectiveLanguage L] :
    PrimrecRel (WellFormed : ℕ → List (Token L) → Prop) :=
  primrecRel_accepts false

theorem primrecRel_wellFormedTerm [EffectiveLanguage L] :
    PrimrecRel (WellFormedTerm : ℕ → List (Token L) → Prop) :=
  primrecRel_accepts true

/-! ### The coding of formulas by numbers -/

/-- The formulas correspond to the words that the machine accepts. -/
noncomputable def codeEquiv (L : Language.{u, v}) (n : ℕ) :
    L.BoundedFormula Empty n ≃ {l : List (Token L) // WellFormed n l} :=
  .ofBijective (fun φ => ⟨code φ, wellFormed_code φ⟩)
    ⟨fun _ _ h => code_injective (congrArg Subtype.val h),
      fun ⟨_, h⟩ => (wellFormed_iff.1 h).imp fun _ h => Subtype.ext h⟩

theorem primrecPred_wellFormed [EffectiveLanguage L] (n : ℕ) :
    PrimrecPred (WellFormed n : List (Token L) → Prop) :=
  primrecRel_wellFormed.comp (.const n) .id

open Classical in
/-- The coding of the words that the machine accepts. -/
@[implicit_reducible]
noncomputable def primcodableWord (L : Language.{u, v}) [Primcodable (Σ k, L.Functions k)]
    [Primcodable (Σ k, L.Relations k)] [EffectiveLanguage L] (n : ℕ) :
    Primcodable {l : List (Token L) // WellFormed n l} :=
  .subtype (primrecPred_wellFormed n)

/-- The coding of formulas by numbers. The number of a formula is the number of its word. With this
instance Mathlib's notions of computability apply to sets of sentences. -/
noncomputable scoped instance primcodableFormula [EffectiveLanguage L] :
    Primcodable (L.BoundedFormula Empty n) :=
  letI := primcodableWord L n
  .ofEquiv _ (codeEquiv L n)

/-- A function with formulas as values is primitive recursive iff the words of its values are. -/
theorem primrec_iff_code [EffectiveLanguage L] {X : Type*} [Primcodable X]
    {f : X → L.BoundedFormula Empty n} : Primrec f ↔ Primrec fun x => code (f x) := by
  let := primcodableWord L n
  classical
  rw [← Primrec.of_equiv_iff (codeEquiv L n),
    ← Primrec.subtypeVal_iff (hp := primrecPred_wellFormed n)]
  rfl

theorem primrec_code [EffectiveLanguage L] :
    Primrec (code : L.BoundedFormula Empty n → _) :=
  primrec_iff_code.1 .id

end FirstOrderCompleteness
