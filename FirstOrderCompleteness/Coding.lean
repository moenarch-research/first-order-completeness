/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FirstOrderCompleteness.Substitution
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.List.OfFn

/-!
# Formulas as words

For questions of computability the formulas in `L.BoundedFormula Empty n` are written as words over
an alphabet of tokens, in prefix notation without brackets. Their only variables are bound
variables. A bound variable is written as its number, counted from the outermost quantifier. So
substitution replaces tokens one by one, with no attention to quantifiers.

* `EffectiveLanguage L`: the symbols of `L` can be coded by numbers such that the arity can be
  computed from the code. Every language with finitely many symbols is of this kind.
* `Token L`, `termCode`, `code`: the alphabet and the word of a formula.
* `code_injective`: a formula can be read off from its word.
* `code_sub`: substitution in words.
-/

@[expose] public section

universe u v

namespace FirstOrderCompleteness

open FirstOrder FirstOrder.Language

/-! ### Languages and tokens -/

/-- The arity of a symbol can be computed from the code of the symbol. The codes are given by
instances of `Primcodable` for the types of all function symbols and of all relation symbols. -/
class EffectiveLanguage (L : Language.{u, v}) [Primcodable (Σ k, L.Functions k)]
    [Primcodable (Σ k, L.Relations k)] : Prop where
  /-- the arity of function symbols -/
  primrec_functions : Primrec fun f : Σ k, L.Functions k => f.1
  /-- the arity of relation symbols -/
  primrec_relations : Primrec fun R : Σ k, L.Relations k => R.1

/-- A language with finitely many symbols is effective, for all codes of the symbols. -/
instance (L : Language.{u, v}) [Primcodable (Σ k, L.Functions k)]
    [Primcodable (Σ k, L.Relations k)] [Finite (Σ k, L.Functions k)]
    [Finite (Σ k, L.Relations k)] : EffectiveLanguage L :=
  ⟨.dom_finite _, .dom_finite _⟩

/-- The tokens: numbers for bound variables, function symbols, relation symbols, and four signs for
falsity, equality, implication and the universal quantifier. -/
abbrev Token (L : Language.{u, v}) : Type max u v :=
  ℕ ⊕ (Σ k, L.Functions k) ⊕ (Σ k, L.Relations k) ⊕ Fin 4

variable {L : Language.{u, v}} {n m : ℕ}

namespace Token

/-- a bound variable -/
abbrev bvar (i : ℕ) : Token L := .inl i
/-- a function symbol -/
abbrev fn {k : ℕ} (f : L.Functions k) : Token L := .inr (.inl ⟨k, f⟩)
/-- a relation symbol -/
abbrev rl {k : ℕ} (R : L.Relations k) : Token L := .inr (.inr (.inl ⟨k, R⟩))
/-- falsity -/
abbrev bot : Token L := .inr (.inr (.inr 0))
/-- equality -/
abbrev eq : Token L := .inr (.inr (.inr 1))
/-- implication -/
abbrev imp : Token L := .inr (.inr (.inr 2))
/-- the universal quantifier -/
abbrev all : Token L := .inr (.inr (.inr 3))

end Token

/-- The word of a term. -/
def termCode : L.Term (Empty ⊕ Fin n) → List (Token L)
  | .var x => [.bvar (Sum.elim Empty.elim Fin.val x)]
  | .func f ts => .fn f :: (List.ofFn fun i => termCode (ts i)).flatten

/-- The word of a formula. -/
def code : ∀ {n : ℕ}, L.BoundedFormula Empty n → List (Token L)
  | _, .falsum => [.bot]
  | _, .equal s t => .eq :: (termCode s ++ termCode t)
  | _, .rel R ts => .rl R :: (List.ofFn fun i => termCode (ts i)).flatten
  | _, .imp φ ψ => .imp :: (code φ ++ code ψ)
  | _, .all φ => .all :: code φ

/-! ### Unique readability -/

private theorem flatten_ofFn_inj {X Y : Type*} {k : ℕ} {c : X → List Y} {ts us : Fin k → X}
    (h : ∀ i, ∀ (u : X) (l l' : List Y), c (ts i) ++ l = c u ++ l' → ts i = u ∧ l = l')
    {l l' : List Y} (e : (List.ofFn fun i => c (ts i)).flatten ++ l =
      (List.ofFn fun i => c (us i)).flatten ++ l') : ts = us ∧ l = l' := by
  induction k with
  | zero => exact ⟨Subsingleton.elim _ _, by simpa using e⟩
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc] at e
    obtain ⟨h₀, e⟩ := h 0 _ _ _ e
    obtain ⟨h₁, e⟩ := ih (ts := fun i => ts i.succ) (us := fun i => us i.succ)
      (fun i => h i.succ) e
    exact ⟨funext (Fin.cases h₀ (congrFun h₁)), e⟩

/-- A term can be read off uniquely from the beginning of a word, whatever follows it. -/
theorem termCode_append_inj (t : L.Term (Empty ⊕ Fin n)) (s : L.Term (Empty ⊕ Fin n))
    (l l' : List (Token L)) (h : termCode t ++ l = termCode s ++ l') : t = s ∧ l = l' := by
  induction t generalizing s l l' with
  | var x =>
    rcases s with y | ⟨f, ts⟩
    · rcases x with a | i
      · exact a.elim
      rcases y with a | j
      · exact a.elim
      simpa [termCode, Fin.val_inj] using h
    · simp [termCode] at h
  | @func k f ts ih =>
    rcases s with y | ⟨g, us⟩
    · simp [termCode] at h
    · simp only [termCode, List.cons_append, List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
      obtain ⟨h, e⟩ := h
      cases h
      obtain ⟨rfl, rfl⟩ := flatten_ofFn_inj ih e
      exact ⟨rfl, rfl⟩

/-- A formula can be read off uniquely from the beginning of a word, whatever follows it. -/
theorem code_append_inj (φ : L.BoundedFormula Empty n) (ψ : L.BoundedFormula Empty n)
    (l l' : List (Token L)) (h : code φ ++ l = code ψ ++ l') : φ = ψ ∧ l = l' := by
  induction φ generalizing l l' with
  | falsum => cases ψ <;> simp_all [code]
  | equal s t =>
    cases ψ with
    | equal s' t' =>
      simp only [code, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h₁⟩ := termCode_append_inj _ _ _ _ h
      obtain ⟨rfl, h₂⟩ := termCode_append_inj _ _ _ _ h₁
      exact ⟨rfl, h₂⟩
    | _ => simp [code] at h
  | rel R ts =>
    cases ψ with
    | rel S us =>
      simp only [code, List.cons_append, List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
      obtain ⟨h, e⟩ := h
      cases h
      obtain ⟨rfl, rfl⟩ := flatten_ofFn_inj (fun i => termCode_append_inj (ts i)) e
      exact ⟨rfl, rfl⟩
    | _ => simp [code] at h
  | imp φ φ' ih ih' =>
    cases ψ with
    | imp ψ ψ' =>
      simp only [code, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h₁⟩ := ih _ _ _ h
      obtain ⟨rfl, h₂⟩ := ih' _ _ _ h₁
      exact ⟨rfl, h₂⟩
    | _ => simp [code] at h
  | all φ ih =>
    cases ψ with
    | all ψ =>
      simp only [code, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h₁⟩ := ih _ _ _ h
      exact ⟨rfl, h₁⟩
    | _ => simp [code] at h

/-- Different terms have different codes. -/
theorem termCode_injective : Function.Injective (termCode : L.Term (Empty ⊕ Fin n) → _) :=
  fun t s h => (termCode_append_inj t s [] [] (by simpa using h)).1

/-- **Unique readability.** -/
theorem code_injective : Function.Injective (code : L.BoundedFormula Empty n → _) :=
  fun φ ψ h => (code_append_inj φ ψ [] [] (by simpa using h)).1

/-! ### Substitution in words -/

/-- Replacement of the bound variables in a word by other words. -/
def subWord (s : ℕ → List (Token L)) (l : List (Token L)) : List (Token L) :=
  l.flatMap (Sum.elim s fun x => [.inr x])

private theorem subWord_append (s : ℕ → List (Token L)) (l l' : List (Token L)) :
    subWord s (l ++ l') = subWord s l ++ subWord s l' := by
  simp [subWord]

private theorem subWord_cons (s : ℕ → List (Token L)) (x) (l : List (Token L)) :
    subWord s (.inr x :: l) = .inr x :: subWord s l := by
  simp [subWord]

private theorem subWord_flatten (s : ℕ → List (Token L)) {k : ℕ} (ts : Fin k → List (Token L)) :
    subWord s (List.ofFn ts).flatten = (List.ofFn fun i => subWord s (ts i)).flatten := by
  induction k with
  | zero => simp [subWord]
  | succ k ih => simp [List.ofFn_succ, subWord_append, ih]

theorem termCode_subst (t : L.Term (Empty ⊕ Fin n)) {σ : Empty ⊕ Fin n → L.Term (Empty ⊕ Fin m)}
    {s : ℕ → List (Token L)} (h : ∀ i : Fin n, s i = termCode (σ (.inr i))) :
    termCode (t.subst σ) = subWord s (termCode t) := by
  induction t with
  | var x =>
    rcases x with a | i
    · exact a.elim
    · simp [termCode, subWord, h]
  | func f ts ih => simp only [Term.subst, termCode, subWord_cons, subWord_flatten, ih]

@[simp]
theorem termCode_liftTerm (t : L.Term (Empty ⊕ Fin n)) : termCode (liftTerm t) = termCode t := by
  induction t with
  | var x =>
    rcases x with a | i
    · exact a.elim
    · rfl
  | func f ts ih => simp only [liftTerm_func, termCode, ih]

/-- **Substitution in words.** The word of `sub φ σ` comes from the word of `φ` by a replacement of
the bound variables. The variables that are bound in `φ` have the numbers from `n` on in `φ`, and
from `m` on in `sub φ σ`. -/
theorem code_sub (φ : L.BoundedFormula Empty n) (σ : Empty ⊕ Fin n → L.Term (Empty ⊕ Fin m))
    {s : ℕ → List (Token L)} (h : ∀ i : Fin n, s i = termCode (σ (.inr i)))
    (h' : ∀ j, s (n + j) = [.bvar (m + j)]) : code (sub φ σ) = subWord s (code φ) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ => simp only [sub, code, termCode_subst _ h, subWord_cons, subWord_append]
  | rel R ts => simp only [sub, code, termCode_subst _ h, subWord_cons, subWord_flatten]
  | imp φ ψ ih ih' => simp only [sub, code, subWord_cons, subWord_append, ih σ h h', ih' σ h h']
  | @all n φ ih =>
    simp only [sub, code, subWord_cons]
    rw [ih (up σ) (fun i => ?_) fun j => ?_]
    · induction i using Fin.lastCases with
      | last => simpa [termCode] using h' 0
      | cast i => simpa using h i
    · rw [Nat.add_right_comm n 1 j, Nat.add_assoc, h', Nat.add_right_comm m 1 j, Nat.add_assoc]

/-- The word of `lift φ`. -/
theorem code_lift (φ : L.BoundedFormula Empty n) :
    code (lift φ) = subWord (fun i => [.bvar (if i < n then i else i + 1)]) (code φ) :=
  code_sub _ _ (fun i => by simp [termCode]) fun j => by
    simp [Nat.add_right_comm]

/-- The word of `inst φ t`. -/
theorem code_inst (φ : L.BoundedFormula Empty (n + 1)) (t : L.Term (Empty ⊕ Fin n)) :
    code (inst φ t) = subWord (fun i => if i < n then [.bvar i] else if i = n then termCode t
      else [.bvar (i - 1)]) (code φ) := by
  refine code_sub _ _ (fun i => ?_) fun j => ?_
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [single, termCode]
  · have h₁ : ¬ n + j + 1 < n := by omega
    have h₂ : n + j + 1 ≠ n := by omega
    simp [h₁, h₂, Nat.add_right_comm n 1 j]

/-- The word of a sentence in a context with `n` variables. -/
theorem code_embed (φ : L.Sentence) :
    code (embed φ : L.BoundedFormula Empty n) = subWord (fun i => [.bvar (n + i)]) (code φ) :=
  code_sub _ _ (fun i => i.elim0) fun j => by simp

end FirstOrderCompleteness
