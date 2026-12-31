/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FirstOrderCompleteness.Completeness
public import FirstOrderCompleteness.Enumeration
public import FirstOrderCompleteness.Parsing

/-!
# The theorems of a theory are recursively enumerable

Let the language be effective, for example a language with finitely many symbols. If the axioms of a
theory are recursively enumerable, then so are its theorems. If the theory is complete as well, then
it is decidable. "Theorem" can be read as "provable sentence" or as "sentence true in all models",
because of the completeness theorem.

For the proof the rules of the calculus are written as rules for words. A judgement is a number `n`
of variables in scope, a list of words for the assumptions, and a word for the conclusion.

* `wordRules`: the rules for words. `wordRule` enumerates their applications by numbers.
* `closure_wordRule_iff`: the rules for words derive the same as the calculus.
* `rePred_provable`, `rePred_models`: the theorems of a recursively enumerable theory are
  recursively enumerable.
* `rePred_valid`: the valid sentences are recursively enumerable.
* `computablePred_models_of_isComplete`: a complete recursively enumerable theory is decidable.
* `computablePred_realize_of_isComplete`: truth in a model of such a theory is decidable.
-/

@[expose] public section

universe u v

namespace FirstOrderCompleteness

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {n : ℕ}

/-! ### Rules for words -/

/-- A judgement: the number of variables in scope, the assumptions and the conclusion. -/
abbrev Judgement (L : Language.{u, v}) : Type max u v :=
  ℕ × List (List (Token L)) × List (Token L)

/-- The word of `lift φ` from the word of `φ`. -/
def liftWord (n : ℕ) (l : List (Token L)) : List (Token L) :=
  subWord (fun i => [.bvar (if i < n then i else i + 1)]) l

/-- The word of `inst φ t` from the words of `φ` and `t`. -/
def instWord (n : ℕ) (t l : List (Token L)) : List (Token L) :=
  subWord (fun i => if i < n then [.bvar i] else if i = n then t else [.bvar (i - 1)]) l

/-- The word of `embed φ` from the word of `φ`. -/
def embedWord (n : ℕ) (l : List (Token L)) : List (Token L) :=
  subWord (fun i => [.bvar (n + i)]) l

/-- The data of an application of a rule: a number for the axiom, the number `n` of variables in
scope, the assumptions, two words for formulas and two words for terms. -/
abbrev RuleData (L : Language.{u, v}) : Type max u v :=
  ℕ × ℕ × List (List (Token L)) × List (Token L) × List (Token L) × List (Token L) × List (Token L)

/-- A rule for words: from the data it computes a conclusion and a list of premises, or nothing if
the data do not have the right form. -/
abbrev WordRule (L : Language.{u, v}) : Type max u v :=
  RuleData L → Option (Judgement L × List (Judgement L))

section Rules

open Classical in
/-- A result that depends on a condition. -/
noncomputable def when {X : Type*} (p : Prop) (x : X) : Option X :=
  if p then some x else none

/-- `Derives.ax`. The function `g` enumerates the words of the axioms. -/
def axRule (g : ℕ → Option (List (Token L))) : WordRule L :=
  fun (k, n, Γ, _, _, _, _) => (g k).map fun w => ((n, Γ, embedWord n w), [])

/-- `Derives.hyp` -/
noncomputable def hypRule : WordRule L :=
  fun (_, n, Γ, a, _, _, _) => when (WellFormed n a ∧ a ∈ Γ) ((n, Γ, a), [])

/-- `Derives.impI` -/
noncomputable def impIRule : WordRule L :=
  fun (_, n, Γ, a, b, _, _) => when (WellFormed n a)
    ((n, Γ, .imp :: (a ++ b)), [(n, a :: Γ, b)])

/-- `Derives.impE` -/
noncomputable def impERule : WordRule L :=
  fun (_, n, Γ, a, b, _, _) => when (WellFormed n a)
    ((n, Γ, b), [(n, Γ, .imp :: (a ++ b)), (n, Γ, a)])

/-- `Derives.raa` -/
noncomputable def raaRule : WordRule L :=
  fun (_, n, Γ, a, _, _, _) => when (WellFormed n a)
    ((n, Γ, a), [(n, (.imp :: (a ++ [.bot])) :: Γ, [.bot])])

/-- `Derives.allI` -/
noncomputable def allIRule : WordRule L :=
  fun (_, n, Γ, a, _, _, _) => when (∀ w ∈ Γ, WellFormed n w)
    ((n, Γ, .all :: a), [(n + 1, Γ.map (liftWord n), a)])

/-- `Derives.allE` -/
noncomputable def allERule : WordRule L :=
  fun (_, n, Γ, a, _, _, t) => when (WellFormedTerm n t)
    ((n, Γ, instWord n t a), [(n, Γ, .all :: a)])

/-- `Derives.eqI` -/
noncomputable def eqIRule : WordRule L :=
  fun (_, n, Γ, _, _, _, t) => when (WellFormedTerm n t) ((n, Γ, .eq :: (t ++ t)), [])

/-- `Derives.eqE` -/
noncomputable def eqERule : WordRule L :=
  fun (_, n, Γ, a, _, s, t) =>
    when (WellFormed (n + 1) a ∧ WellFormedTerm n s ∧ WellFormedTerm n t)
      ((n, Γ, instWord n t a), [(n, Γ, .eq :: (s ++ t)), (n, Γ, instWord n s a)])

/-- `Derives.fresh` -/
noncomputable def freshRule : WordRule L :=
  fun (_, n, Γ, a, _, _, _) => when ((∀ w ∈ Γ, WellFormed n w) ∧ WellFormed n a)
    ((n, Γ, a), [(n + 1, Γ.map (liftWord n), liftWord n a)])

/-- All rules. -/
noncomputable def wordRules (g : ℕ → Option (List (Token L))) : List (WordRule L) :=
  [axRule g, hypRule, impIRule, impERule, raaRule, allIRule, allERule, eqIRule, eqERule, freshRule]

end Rules

/-! ### The rules are correct -/

/-- What a judgement means: its last word is the word of a formula that is derivable from the
formulas whose words are in the list. -/
def Holds (T : L.Theory) (j : Judgement L) : Prop :=
  ∃ φ : L.BoundedFormula Empty j.1, code φ = j.2.2 ∧ Derives T {ψ | code ψ ∈ j.2.1} φ

private theorem holds_mk {T : L.Theory} {Γ : List (List (Token L))} {w : List (Token L)} :
    Holds T (n, Γ, w) ↔ ∃ φ : L.BoundedFormula Empty n, code φ = w ∧ Derives T {ψ | code ψ ∈ Γ} φ :=
  Iff.rfl

private theorem when_eq_some {X : Type*} {p : Prop} {x y : X} :
    when p x = some y ↔ p ∧ x = y := by
  unfold when
  split_ifs with h <;> simp [h]

private theorem setOf_code_cons (φ : L.BoundedFormula Empty n) (Γ : List (List (Token L))) :
    {ψ : L.BoundedFormula Empty n | code ψ ∈ code φ :: Γ} = insert φ {ψ | code ψ ∈ Γ} := by
  ext ψ
  simp [code_injective.eq_iff]

private theorem setOf_code_lift {Γ : List (List (Token L))} (h : ∀ w ∈ Γ, WellFormed n w) :
    {ψ : L.BoundedFormula Empty (n + 1) | code ψ ∈ Γ.map (liftWord n)} =
      lift '' {ψ : L.BoundedFormula Empty n | code ψ ∈ Γ} := by
  ext ψ
  constructor
  · intro hψ
    obtain ⟨w, hw, h'⟩ := List.mem_map.1 hψ
    obtain ⟨φ, rfl⟩ := wellFormed_iff.1 (h w hw)
    exact ⟨φ, hw, code_injective ((code_lift φ).trans h')⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact List.mem_map.2 ⟨_, hφ, (code_lift φ).symm⟩

private theorem eq_imp_of_code {φ χ : L.BoundedFormula Empty n} {b : List (Token L)}
    (h : code χ = .imp :: (code φ ++ b)) : ∃ ψ, χ = φ.imp ψ ∧ code ψ = b := by
  cases χ with
  | imp φ' ψ =>
    simp only [code, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h'⟩ := code_append_inj _ _ _ _ h
    exact ⟨ψ, rfl, h'⟩
  | _ => simp [code] at h

private theorem eq_all_of_code {χ : L.BoundedFormula Empty n} {a : List (Token L)}
    (h : code χ = .all :: a) : ∃ φ, χ = φ.all ∧ code φ = a := by
  cases χ with
  | all φ => exact ⟨φ, rfl, by simpa [code] using h⟩
  | _ => simp [code] at h

/-- If the premises of a rule hold, then so does the conclusion. -/
theorem holds_of_mem_wordRules {T : L.Theory} {g : ℕ → Option (List (Token L))}
    (hg : ∀ k w, g k = some w → ∃ ψ ∈ T, code ψ = w) {f : WordRule L} (hf : f ∈ wordRules g)
    {d : RuleData L} {j : Judgement L} {ps : List (Judgement L)} (h : f d = some (j, ps))
    (hps : ∀ p ∈ ps, Holds T p) : Holds T j := by
  obtain ⟨k, n, Γ, a, b, s, t⟩ := d
  simp only [wordRules, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, hw, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨ψ, hψ, rfl⟩ := hg k w hw
    exact ⟨embed ψ, code_embed ψ, .ax hψ⟩
  all_goals
    obtain ⟨hc, e⟩ := when_eq_some.1 h
    clear h
    cases e
  · obtain ⟨φ, rfl⟩ := wellFormed_iff.1 hc.1
    exact ⟨φ, rfl, .hyp hc.2⟩
  · obtain ⟨φ, rfl⟩ := wellFormed_iff.1 hc
    obtain ⟨ψ, hψ, h⟩ := holds_mk.1 (hps _ (List.mem_cons_self ..))
    subst hψ
    exact ⟨φ.imp ψ, rfl, .impI ((setOf_code_cons φ Γ) ▸ h)⟩
  · obtain ⟨φ, rfl⟩ := wellFormed_iff.1 hc
    obtain ⟨χ, hχ, h⟩ := holds_mk.1 (hps _ (List.mem_cons_self ..))
    obtain ⟨φ', hφ, h'⟩ := holds_mk.1 (hps (n, Γ, code φ) (by simp))
    obtain rfl : φ' = φ := code_injective hφ
    obtain ⟨ψ, rfl, rfl⟩ := eq_imp_of_code hχ
    exact ⟨ψ, rfl, .impE h h'⟩
  · obtain ⟨φ, rfl⟩ := wellFormed_iff.1 hc
    obtain ⟨ψ, hψ, h⟩ := holds_mk.1 (hps _ (List.mem_cons_self ..))
    obtain rfl : ψ = ⊥ := code_injective hψ
    exact ⟨φ, rfl, .raa ((setOf_code_cons φ.not Γ) ▸ h)⟩
  · obtain ⟨φ, hφ, h⟩ := holds_mk.1 (hps _ (List.mem_cons_self ..))
    subst hφ
    exact ⟨φ.all, rfl, .allI ((setOf_code_lift hc) ▸ h)⟩
  · obtain ⟨t, rfl⟩ := wellFormedTerm_iff.1 hc
    obtain ⟨χ, hχ, h⟩ := holds_mk.1 (hps _ (List.mem_cons_self ..))
    obtain ⟨φ, rfl, rfl⟩ := eq_all_of_code hχ
    exact ⟨inst φ t, code_inst φ t, .allE h t⟩
  · obtain ⟨t, rfl⟩ := wellFormedTerm_iff.1 hc
    exact ⟨t.bdEqual t, rfl, .eqI t⟩
  · obtain ⟨hφ, hs, ht⟩ := hc
    obtain ⟨φ, rfl⟩ := wellFormed_iff.1 hφ
    obtain ⟨s, rfl⟩ := wellFormedTerm_iff.1 hs
    obtain ⟨t, rfl⟩ := wellFormedTerm_iff.1 ht
    obtain ⟨χ, hχ, h⟩ := holds_mk.1 (hps _ (List.mem_cons_self ..))
    obtain rfl : χ = s.bdEqual t := code_injective hχ
    obtain ⟨χ, hχ, h'⟩ :=
      holds_mk.1 (hps (n, Γ, instWord n (termCode s) (code φ)) (by simp))
    obtain rfl : χ = inst φ s := code_injective (hχ.trans (code_inst φ s).symm)
    exact ⟨inst φ t, code_inst φ t, .eqE φ h h'⟩
  · obtain ⟨φ, rfl⟩ := wellFormed_iff.1 hc.2
    obtain ⟨χ, hχ, h⟩ := holds_mk.1 (hps _ (List.mem_cons_self ..))
    obtain rfl : χ = lift φ := code_injective (hχ.trans (code_lift φ).symm)
    exact ⟨φ, rfl, .fresh ((setOf_code_lift hc.1) ▸ h)⟩

/-! ### The rules are complete -/

section Enumerated

variable [Primcodable (Σ k, L.Functions k)] [Primcodable (Σ k, L.Relations k)]

/-- The rules for words, enumerated by numbers. A number is the code of a rule and its data. -/
noncomputable def wordRule (g : ℕ → Option (List (Token L))) (k : ℕ) :
    Option (Judgement L × List (Judgement L)) :=
  (Encodable.decode (α := ℕ × RuleData L) k).bind fun p => (wordRules g)[p.1]?.bind fun f => f p.2

theorem closure_of_mem_wordRules {g : ℕ → Option (List (Token L))} {f : WordRule L}
    (hf : f ∈ wordRules g) (d : RuleData L) {j : Judgement L} {ps : List (Judgement L)}
    (h : f d = some (j, ps)) (hps : ∀ p ∈ ps, Closure (wordRule g) p) :
    Closure (wordRule g) j := by
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 hf
  exact .intro (k := Encodable.encode (r, d)) (by simp [wordRule, hr, h]) hps

private theorem when_pos {X : Type*} {p : Prop} (h : p) (x : X) : when p x = some x :=
  when_eq_some.2 ⟨h, rfl⟩

theorem closure_of_derives {T : L.Theory} {g : ℕ → Option (List (Token L))}
    (hg : ∀ ψ ∈ T, ∃ k, g k = some (code ψ)) {Γ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty n} (h : Derives T Γ φ) (l : List (L.BoundedFormula Empty n))
    (hl : ∀ ψ ∈ Γ, ψ ∈ l) : Closure (wordRule g) (n, l.map code, code φ) := by
  have hlift : ∀ {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {l : List (L.BoundedFormula Empty n)},
      (∀ ψ ∈ Γ, ψ ∈ l) → ∀ ψ ∈ lift '' Γ, ψ ∈ l.map lift := by
    rintro n Γ l hl _ ⟨ψ, hψ, rfl⟩
    exact List.mem_map_of_mem (hl ψ hψ)
  have hmap : ∀ {n : ℕ} (l : List (L.BoundedFormula Empty n)),
      (l.map lift).map code = (l.map code).map (liftWord n) := by
    intro n l
    simp only [List.map_map]
    exact List.map_congr_left fun φ _ => code_lift φ
  have hwf : ∀ {n : ℕ} (l : List (L.BoundedFormula Empty n)), ∀ w ∈ l.map code, WellFormed n w := by
    intro n l w hw
    obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hw
    exact wellFormed_code φ
  have hcons : ∀ {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {l : List (L.BoundedFormula Empty n)}
      (φ), (∀ ψ ∈ Γ, ψ ∈ l) → ∀ ψ ∈ insert φ Γ, ψ ∈ φ :: l := by
    rintro n Γ l φ hl ψ (rfl | h)
    exacts [List.mem_cons_self .., List.mem_cons_of_mem _ (hl ψ h)]
  have ht := fun {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) => wellFormedTerm_iff.2 ⟨t, rfl⟩
  induction h with
  | @ax n Γ ψ h =>
    obtain ⟨k, hk⟩ := hg ψ h
    refine closure_of_mem_wordRules (f := axRule g) (by simp [wordRules])
      (k, n, l.map code, [], [], [], []) (ps := []) ?_ (by simp)
    simp only [axRule, hk, Option.map_some, code_embed]
    rfl
  | @hyp n Γ φ h =>
    exact closure_of_mem_wordRules (f := hypRule) (by simp [wordRules])
      (0, n, l.map code, code φ, [], [], [])
      (when_pos ⟨wellFormed_code φ, List.mem_map_of_mem (hl φ h)⟩ _) (by simp)
  | @impI n Γ φ ψ _ ih =>
    exact closure_of_mem_wordRules (f := impIRule) (by simp [wordRules])
      (0, n, l.map code, code φ, code ψ, [], []) (when_pos (wellFormed_code φ) _)
      (by simpa using ih (φ :: l) (hcons φ hl))
  | @impE n Γ φ ψ _ _ ih ih' =>
    exact closure_of_mem_wordRules (f := impERule) (by simp [wordRules])
      (0, n, l.map code, code φ, code ψ, [], []) (when_pos (wellFormed_code φ) _)
      (by simpa using ⟨ih l hl, ih' l hl⟩)
  | @raa n Γ φ _ ih =>
    exact closure_of_mem_wordRules (f := raaRule) (by simp [wordRules])
      (0, n, l.map code, code φ, [], [], []) (when_pos (wellFormed_code φ) _)
      (by simpa using! ih (φ.not :: l) (hcons _ hl))
  | @allI n Γ φ _ ih =>
    exact closure_of_mem_wordRules (f := allIRule) (by simp [wordRules])
      (0, n, l.map code, code φ, [], [], []) (when_pos (hwf l) _)
      (by simpa only [List.mem_singleton, forall_eq, hmap] using ih _ (hlift hl))
  | @allE n Γ φ _ t ih =>
    rw [code_inst]
    exact closure_of_mem_wordRules (f := allERule) (by simp [wordRules])
      (0, n, l.map code, code φ, [], [], termCode t) (when_pos (ht t) _)
      (by simpa using! ih l hl)
  | @eqI n Γ t =>
    exact closure_of_mem_wordRules (f := eqIRule) (by simp [wordRules])
      (0, n, l.map code, [], [], [], termCode t) (when_pos (ht t) _) (by simp)
  | @eqE n Γ s t φ _ _ ih ih' =>
    rw [code_inst]
    have h := ih' l hl
    rw [code_inst] at h
    exact closure_of_mem_wordRules (f := eqERule) (by simp [wordRules])
      (0, n, l.map code, code φ, [], termCode s, termCode t)
      (when_pos ⟨wellFormed_code φ, ht s, ht t⟩ _) (by simpa using! ⟨ih l hl, h⟩)
  | @fresh n Γ φ _ ih =>
    have h := ih _ (hlift hl)
    rw [hmap, code_lift] at h
    exact closure_of_mem_wordRules (f := freshRule) (by simp [wordRules])
      (0, n, l.map code, code φ, [], [], []) (when_pos ⟨hwf l, wellFormed_code φ⟩ _)
      (by simpa using! h)

/-- **The rules for words derive the same as the calculus.** The function `g` enumerates the words
of the axioms in `T`. -/
theorem closure_wordRule_iff {T : L.Theory} {g : ℕ → Option (List (Token L))}
    (hg : ∀ w, (∃ ψ ∈ T, code ψ = w) ↔ ∃ k, g k = some w) (φ : L.BoundedFormula Empty n) :
    Closure (wordRule g) (n, [], code φ) ↔ T ⊢ᵇ φ := by
  constructor
  · intro h
    have key : ∀ {j}, Closure (wordRule g) j → Holds T j := by
      intro j h
      induction h with
      | @intro k j ps h _ ih =>
        simp only [wordRule, Option.bind_eq_some_iff] at h
        obtain ⟨p, -, f, hf, h⟩ := h
        exact holds_of_mem_wordRules (fun k w h => (hg w).2 ⟨k, h⟩) (List.mem_of_getElem? hf) h ih
    obtain ⟨ψ, hψ, h'⟩ := holds_mk.1 (key h)
    obtain rfl : ψ = φ := code_injective hψ
    simpa [Provable] using h'
  · exact fun h => closure_of_derives (fun ψ hψ => (hg _).1 ⟨ψ, hψ, rfl⟩) h [] (by simp)

/-! ### Computability -/

section Primrec

omit [Primcodable (Σ k, L.Functions k)] [Primcodable (Σ k, L.Relations k)] in
private theorem primrec_when {X Y : Type*} [Primcodable X] [Primcodable Y] {p : X → Prop}
    {f : X → Y} (hp : PrimrecPred p) (hf : Primrec f) : Primrec fun x => when (p x) (f x) := by
  classical
  exact (Primrec.ite hp (Primrec.option_some.comp hf) (.const none)).of_eq fun x => by
    simp only [when]

variable {X : Type*} [Primcodable X]

private theorem primrec_subWord {s : X → ℕ → List (Token L)} {l : X → List (Token L)}
    (hs : Primrec₂ s) (hl : Primrec l) : Primrec fun x => subWord (s x) (l x) := by
  refine Primrec.list_flatMap (g := fun x y => Sum.elim (s x) (fun z => [.inr z]) y) hl (.mk ?_)
  refine (Primrec.sumCasesOn (f := fun p : X × Token L => p.2) (g := fun p i => s p.1 i)
    (h := fun _ z => [.inr z]) .snd (.mk (hs.comp (Primrec.fst.comp .fst) .snd))
    (.mk (Primrec.list_cons.comp (Primrec.sumInr.comp .snd) (.const [])))).of_eq fun p => ?_
  rcases p.2 with i | z <;> rfl

private theorem primrec_bvar : Primrec fun i : ℕ => ([.bvar i] : List (Token L)) :=
  Primrec.list_cons.comp Primrec.sumInl (.const [])

private theorem primrec_liftWord :
    Primrec₂ (liftWord : ℕ → List (Token L) → List (Token L)) :=
  .mk (primrec_subWord (.mk (primrec_bvar.comp (Primrec.ite
    (Primrec.nat_lt.comp .snd (Primrec.fst.comp .fst)) .snd (Primrec.succ.comp .snd)))) .snd)

private theorem primrec_instWord {n : X → ℕ} {t l : X → List (Token L)} (hn : Primrec n)
    (ht : Primrec t) (hl : Primrec l) : Primrec fun x => instWord (n x) (t x) (l x) :=
  primrec_subWord (.mk (Primrec.ite (Primrec.nat_lt.comp .snd (hn.comp .fst))
    (primrec_bvar.comp .snd) (Primrec.ite (Primrec.eq.comp .snd (hn.comp .fst)) (ht.comp .fst)
      (primrec_bvar.comp (Primrec.nat_sub.comp .snd (.const 1)))))) hl

private theorem primrec_embedWord :
    Primrec₂ (embedWord : ℕ → List (Token L) → List (Token L)) :=
  .mk (primrec_subWord (.mk (primrec_bvar.comp (Primrec.nat_add.comp (Primrec.fst.comp .fst) .snd)))
    .snd)

/-- The rules for words are primitive recursive. -/
theorem primrec_of_mem_wordRules [EffectiveLanguage L] {g : ℕ → Option (List (Token L))}
    (hg : Primrec g) {f : WordRule L} (hf : f ∈ wordRules g) : Primrec f := by
  have hk : Primrec fun d : RuleData L => d.1 := .fst
  have h₁ : Primrec fun d : RuleData L => d.2 := .snd
  have hn : Primrec fun d : RuleData L => d.2.1 := Primrec.fst.comp h₁
  have h₂ : Primrec fun d : RuleData L => d.2.2 := Primrec.snd.comp h₁
  have hΓ : Primrec fun d : RuleData L => d.2.2.1 := Primrec.fst.comp h₂
  have h₃ : Primrec fun d : RuleData L => d.2.2.2 := Primrec.snd.comp h₂
  have ha : Primrec fun d : RuleData L => d.2.2.2.1 := Primrec.fst.comp h₃
  have h₄ : Primrec fun d : RuleData L => d.2.2.2.2 := Primrec.snd.comp h₃
  have hb : Primrec fun d : RuleData L => d.2.2.2.2.1 := Primrec.fst.comp h₄
  have h₅ : Primrec fun d : RuleData L => d.2.2.2.2.2 := Primrec.snd.comp h₄
  have hs : Primrec fun d : RuleData L => d.2.2.2.2.2.1 := Primrec.fst.comp h₅
  have ht : Primrec fun d : RuleData L => d.2.2.2.2.2.2 := Primrec.snd.comp h₅
  -- how judgements and lists of premises are put together
  have hj {n : RuleData L → ℕ} {Γ : RuleData L → List (List (Token L))}
      {w : RuleData L → List (Token L)} (h : Primrec n) (h' : Primrec Γ) (h'' : Primrec w) :
      Primrec fun d => ((n d, Γ d, w d) : Judgement L) := h.pair (h'.pair h'')
  have h0 : Primrec fun _ : RuleData L => ([] : List (Judgement L)) := .const []
  have h1 {p : RuleData L → Judgement L} (h : Primrec p) : Primrec fun d => [p d] :=
    Primrec.list_cons.comp h h0
  have h2 {p q : RuleData L → Judgement L} (h : Primrec p) (h' : Primrec q) :
      Primrec fun d => [p d, q d] := Primrec.list_cons.comp h (h1 h')
  have hc (x : Token L) {w : RuleData L → List (Token L)} (h : Primrec w) :
      Primrec fun d => x :: w d := Primrec.list_cons.comp (.const x) h
  have happ {v w : RuleData L → List (Token L)} (h : Primrec v) (h' : Primrec w) :
      Primrec fun d => v d ++ w d := Primrec.list_append.comp h h'
  -- the conditions
  have hwa : PrimrecPred fun d : RuleData L => WellFormed d.2.1 d.2.2.2.1 :=
    primrecRel_wellFormed.comp hn ha
  have hwt : PrimrecPred fun d : RuleData L => WellFormedTerm d.2.1 d.2.2.2.2.2.2 :=
    primrecRel_wellFormedTerm.comp hn ht
  have hwΓ : PrimrecPred fun d : RuleData L => ∀ w ∈ d.2.2.1, WellFormed d.2.1 w :=
    primrecRel_wellFormed.swap.forall_mem_list.comp hΓ hn
  have hmem : PrimrecPred fun d : RuleData L => d.2.2.2.1 ∈ d.2.2.1 :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp hΓ ha).of_eq fun d => by simp
  have hup : Primrec fun d : RuleData L => d.2.1 + 1 := Primrec.succ.comp hn
  have hlΓ : Primrec fun d : RuleData L => d.2.2.1.map (liftWord d.2.1) :=
    Primrec.list_map hΓ (.mk (primrec_liftWord.comp (hn.comp .fst) .snd))
  simp only [wordRules, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Primrec.option_map (hg.comp hk)
      (g := fun d w => ((d.2.1, d.2.2.1, embedWord d.2.1 w), []))
      (.mk (((hn.comp .fst).pair ((hΓ.comp .fst).pair (primrec_embedWord.comp (hn.comp .fst) .snd))
        ).pair (.const ([] : List (Judgement L)))))
  · exact primrec_when (hwa.and hmem) ((hj hn hΓ ha).pair h0)
  · exact primrec_when hwa ((hj hn hΓ (hc _ (happ ha hb))).pair
      (h1 (hj hn (Primrec.list_cons.comp ha hΓ) hb)))
  · exact primrec_when hwa ((hj hn hΓ hb).pair (h2 (hj hn hΓ (hc _ (happ ha hb))) (hj hn hΓ ha)))
  · exact primrec_when hwa ((hj hn hΓ ha).pair (h1 (hj hn
      (Primrec.list_cons.comp (hc _ (happ ha (.const [Token.bot]))) hΓ) (.const [Token.bot]))))
  · exact primrec_when hwΓ ((hj hn hΓ (hc _ ha)).pair (h1 (hj hup hlΓ ha)))
  · exact primrec_when hwt ((hj hn hΓ (primrec_instWord hn ht ha)).pair (h1 (hj hn hΓ (hc _ ha))))
  · exact primrec_when hwt ((hj hn hΓ (hc _ (happ ht ht))).pair h0)
  · exact primrec_when ((primrecRel_wellFormed.comp hup ha).and
      ((primrecRel_wellFormedTerm.comp hn hs).and hwt))
      ((hj hn hΓ (primrec_instWord hn ht ha)).pair
        (h2 (hj hn hΓ (hc _ (happ hs ht))) (hj hn hΓ (primrec_instWord hn hs ha))))
  · exact primrec_when (hwΓ.and hwa)
      ((hj hn hΓ ha).pair (h1 (hj hup hlΓ (primrec_liftWord.comp hn ha))))

private theorem primrec_select {Y Z : Type*} [Primcodable Y] [Primcodable Z]
    {fs : List (Y → Option Z)} (h : ∀ f ∈ fs, Primrec f) :
    Primrec fun p : ℕ × Y => fs[p.1]?.bind fun f => f p.2 := by
  induction fs with
  | nil => exact (Primrec.const none).of_eq fun p => by simp
  | cons f fs ih =>
    have ih := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    refine (Primrec.nat_casesOn (f := fun p : ℕ × Y => p.1) (g := fun p => f p.2)
      (h := fun p k => fs[k]?.bind fun f => f p.2) .fst
      ((h f (List.mem_cons_self ..)).comp .snd)
      (.mk (ih.comp (Primrec.snd.pair (Primrec.snd.comp .fst))))).of_eq fun p => ?_
    rcases p with ⟨_ | k, y⟩ <;> simp

theorem primrec_wordRule [EffectiveLanguage L] {g : ℕ → Option (List (Token L))}
    (hg : Primrec g) : Primrec (wordRule g) :=
  Primrec.option_bind .decode
    (.mk ((primrec_select fun _ hf => primrec_of_mem_wordRules hg hf).comp .snd))

end Primrec

/-! ### The theorems -/

variable [EffectiveLanguage L] {T : L.Theory}

/-- **If the axioms of a theory are recursively enumerable, then so are the formulas that are
provable from it.** The formulas can have `n` bound variables in scope. For sentences `n` is 0. -/
theorem rePred_provable (hT : REPred (· ∈ T)) (n : ℕ) :
    REPred fun φ : L.BoundedFormula Empty n => T ⊢ᵇ φ := by
  obtain ⟨g, hg, hg'⟩ := exists_enum hT
  have hw : Primrec fun k => (g k).map code :=
    Primrec.option_map hg (.mk (primrec_code.comp .snd))
  have hw' : ∀ w, (∃ ψ ∈ T, code ψ = w) ↔ ∃ k, (g k).map code = some w := by
    intro w
    simp only [Option.map_eq_some_iff, hg']
    exact ⟨fun ⟨ψ, ⟨k, h⟩, h'⟩ => ⟨k, ψ, h, h'⟩, fun ⟨k, ψ, h, h'⟩ => ⟨ψ, ⟨k, h⟩, h'⟩⟩
  have hf : Primrec fun φ : L.BoundedFormula Empty n => ((n, [], code φ) : Judgement L) :=
    (Primrec.const n).pair ((Primrec.const []).pair primrec_code)
  exact (rePred_comp (rePred_closure (primrec_wordRule hw)) hf.to_comp).of_eq
    (closure_wordRule_iff hw')

/-- **The sentences that are true in all models of a recursively enumerable theory are recursively
enumerable.** -/
theorem rePred_models (hT : REPred (· ∈ T)) : REPred fun φ : L.Sentence => T ⊨ᵇ φ :=
  (rePred_provable hT 0).of_eq fun _ => provable_iff_models

/-- The sentences that are true in all structures are recursively enumerable. -/
theorem rePred_valid : REPred fun φ : L.Sentence => (∅ : L.Theory) ⊨ᵇ φ :=
  rePred_models (rePred_of_finite Set.finite_empty)

theorem primrec_not : Primrec fun φ : L.Sentence => φ.not :=
  primrec_iff_code.2 (Primrec.list_cons.comp (.const Token.imp)
    (Primrec.list_append.comp primrec_code (.const [Token.bot])))

/-- **A complete recursively enumerable theory is decidable.** -/
theorem computablePred_models_of_isComplete (hT : REPred (· ∈ T)) (hc : T.IsComplete) :
    ComputablePred fun φ : L.Sentence => T ⊨ᵇ φ := by
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨rePred_models hT, ?_⟩
  exact (rePred_comp (rePred_models hT) primrec_not.to_comp).of_eq hc.models_not_iff

/-- Truth in a model of a complete recursively enumerable theory is decidable. -/
theorem computablePred_realize_of_isComplete (hT : REPred (· ∈ T)) (hc : T.IsComplete) (M : Type*)
    [L.Structure M] [M ⊨ T] [Nonempty M] : ComputablePred fun φ : L.Sentence => M ⊨ φ :=
  (computablePred_models_of_isComplete hT hc).of_eq fun φ => (hc.realize_sentence_iff φ M).symm

end Enumerated

end FirstOrderCompleteness
