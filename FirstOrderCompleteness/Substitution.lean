/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.ModelTheory.Semantics

/-!
# Substitution in Mathlib's first-order formulas

A formula `φ : L.BoundedFormula α n` of Mathlib has two kinds of variables that a quantifier in `φ`
does not bind: the free variables in `α`, and the variables in `Fin n`. The next quantifier binds
the last variable of `Fin (n + 1)`. Mathlib's `BoundedFormula.subst` replaces the first kind. Here
both kinds are replaced at the same time, which is what the rules for the quantifiers need.

* `sub φ σ`: the formula `φ` with a term `σ x` for every variable `x : α ⊕ Fin n`. Bound variables
  are not captured.
* `lift φ`: the formula `φ` with one more variable in scope, which does not occur in it.
* `inst φ t`: the formula `φ` with the term `t` for the last variable.
* `embed φ`: a sentence as a formula in any context.
* `sub_sub`, `sub_var`, `sub_congr`: the usual laws of substitution.
* `realize_sub`: the substitution lemma for truth in a structure.
* `sub_eq_subst`: Mathlib's `BoundedFormula.subst` is a special case.
-/

@[expose] public section

universe u v w w' w''

namespace FirstOrderCompleteness

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {α : Type w} {β : Type w'} {γ : Type w''} {n m k : ℕ}

/-! ### Terms -/

/-- Two substitutions in a term, one after the other, are one substitution. -/
theorem subst_subst {α β γ : Type*} (t : L.Term α) (f : α → L.Term β) (g : β → L.Term γ) :
    (t.subst f).subst g = t.subst fun a => (f a).subst g := by
  induction t with
  | var => rfl
  | func _ _ ih => simp [ih]

theorem subst_var {α : Type*} (t : L.Term α) : t.subst var = t := by
  induction t with
  | var => rfl
  | func _ _ ih => simp [ih]

theorem subst_relabel {α β γ : Type*} (t : L.Term α) (f : α → β) (g : β → L.Term γ) :
    (t.relabel f).subst g = t.subst (g ∘ f) := by
  induction t with
  | var => rfl
  | func _ _ ih => simp [ih]

theorem relabel_subst {α β γ : Type*} (t : L.Term α) (f : α → L.Term β) (g : β → γ) :
    (t.subst f).relabel g = t.subst fun a => (f a).relabel g := by
  induction t with
  | var => rfl
  | func _ _ ih => simp [ih]

theorem relabel_eq_subst {α β : Type*} (t : L.Term α) (f : α → β) :
    t.relabel f = t.subst fun a => var (f a) := by
  induction t with
  | var => rfl
  | func _ _ ih => simp [ih]

@[simp]
theorem apply₁_subst {α β : Type*} (f : L.Functions 1) (t : L.Term α) (σ : α → L.Term β) :
    (f.apply₁ t).subst σ = f.apply₁ (t.subst σ) :=
  congrArg (func f) (funext fun i => by simp)

@[simp]
theorem apply₂_subst {α β : Type*} (f : L.Functions 2) (s t : L.Term α) (σ : α → L.Term β) :
    (f.apply₂ s t).subst σ = f.apply₂ (s.subst σ) (t.subst σ) :=
  congrArg (func f) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

@[simp]
theorem constant_subst {α β : Type*} (c : L.Constants) (σ : α → L.Term β) :
    (c.term : L.Term α).subst σ = c.term :=
  congrArg (func c) (Subsingleton.elim _ _)

/-- A term with one more bound variable in scope, which does not occur in it. -/
def liftTerm (t : L.Term (α ⊕ Fin n)) : L.Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

@[simp]
theorem liftTerm_var (x : α ⊕ Fin n) :
    liftTerm (var x : L.Term (α ⊕ Fin n)) = var (Sum.map id Fin.castSucc x) := rfl

@[simp]
theorem liftTerm_func {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    liftTerm (func f ts) = func f fun i => liftTerm (ts i) := rfl

@[simp]
theorem liftTerm_apply₁ (f : L.Functions 1) (t : L.Term (α ⊕ Fin n)) :
    liftTerm (f.apply₁ t) = f.apply₁ (liftTerm t) :=
  congrArg (func f) (funext fun i => by simp [liftTerm])

@[simp]
theorem liftTerm_apply₂ (f : L.Functions 2) (s t : L.Term (α ⊕ Fin n)) :
    liftTerm (f.apply₂ s t) = f.apply₂ (liftTerm s) (liftTerm t) :=
  congrArg (func f) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-! ### Formulas -/

/-- The substitution `σ` under a quantifier: the new bound variable stays, and the terms of `σ` are
lifted. -/
def up (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) : α ⊕ Fin (n + 1) → L.Term (β ⊕ Fin (m + 1)) :=
  Sum.elim (fun a => liftTerm (σ (.inl a)))
    (Fin.snoc (α := fun _ => L.Term (β ⊕ Fin (m + 1))) (fun i => liftTerm (σ (.inr i)))
      (var (.inr (Fin.last m))))

section up

variable (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m))

@[simp]
theorem up_inl (a : α) : up σ (.inl a) = liftTerm (σ (.inl a)) := rfl

@[simp]
theorem up_castSucc (i : Fin n) : up σ (.inr i.castSucc) = liftTerm (σ (.inr i)) := by
  simp [up]

@[simp]
theorem up_last : up σ (.inr (Fin.last n)) = var (.inr (Fin.last m)) := by
  simp [up]

@[simp]
theorem up_map (x : α ⊕ Fin n) : up σ (Sum.map id Fin.castSucc x) = liftTerm (σ x) := by
  cases x <;> simp

/-- The value at a bound variable, for computations with concrete formulas. -/
theorem up_inr (i : Fin (n + 1)) : up σ (.inr i) =
    if h : i.val < n then liftTerm (σ (.inr ⟨i, h⟩)) else var (.inr (Fin.last m)) := by
  simp only [up, Sum.elim_inr, Fin.snoc]
  rfl

end up

/-- Two functions on `α ⊕ Fin (n + 1)` are equal if they agree on the variables that were there
before and on the last one. -/
theorem funext_up {δ : Type*} {f g : α ⊕ Fin (n + 1) → δ}
    (h : ∀ x : α ⊕ Fin n, f (Sum.map id Fin.castSucc x) = g (Sum.map id Fin.castSucc x))
    (hl : f (.inr (Fin.last n)) = g (.inr (Fin.last n))) : f = g := by
  funext x
  rcases x with a | i
  · exact h (.inl a)
  · induction i using Fin.lastCases with
    | last => exact hl
    | cast i => exact h (.inr i)

/-- The formula `φ` with the term `σ x` for every variable `x`, whether it is free or bound outside
of `φ`. -/
def sub : ∀ {n m : ℕ}, L.BoundedFormula α n → (α ⊕ Fin n → L.Term (β ⊕ Fin m)) →
    L.BoundedFormula β m
  | _, _, .falsum, _ => .falsum
  | _, _, .equal t₁ t₂, σ => .equal (t₁.subst σ) (t₂.subst σ)
  | _, _, .rel R ts, σ => .rel R fun i => (ts i).subst σ
  | _, _, .imp φ ψ, σ => .imp (sub φ σ) (sub ψ σ)
  | _, _, .all φ, σ => .all (sub φ (up σ))

section sub

variable (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m))

@[simp]
theorem sub_bot : sub (⊥ : L.BoundedFormula α n) σ = ⊥ := rfl

@[simp]
theorem sub_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    sub (t₁.bdEqual t₂) σ = (t₁.subst σ).bdEqual (t₂.subst σ) := rfl

@[simp]
theorem sub_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    sub (R.boundedFormula ts) σ = R.boundedFormula fun i => (ts i).subst σ := rfl

@[simp]
theorem sub_rel₁ (R : L.Relations 1) (t : L.Term (α ⊕ Fin n)) :
    sub (R.boundedFormula₁ t) σ = R.boundedFormula₁ (t.subst σ) := by
  rw [Relations.boundedFormula₁, sub_rel]
  exact congrArg _ (funext fun i => by simp)

@[simp]
theorem sub_rel₂ (R : L.Relations 2) (s t : L.Term (α ⊕ Fin n)) :
    sub (R.boundedFormula₂ s t) σ = R.boundedFormula₂ (s.subst σ) (t.subst σ) := by
  rw [Relations.boundedFormula₂, sub_rel]
  exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

@[simp]
theorem sub_imp (φ ψ : L.BoundedFormula α n) : sub (φ.imp ψ) σ = (sub φ σ).imp (sub ψ σ) := rfl

@[simp]
theorem sub_not (φ : L.BoundedFormula α n) : sub φ.not σ = (sub φ σ).not := rfl

@[simp]
theorem sub_all (φ : L.BoundedFormula α (n + 1)) : sub φ.all σ = (sub φ (up σ)).all := rfl

@[simp]
theorem sub_ex (φ : L.BoundedFormula α (n + 1)) : sub φ.ex σ = (sub φ (up σ)).ex := rfl

@[simp]
theorem sub_inf (φ ψ : L.BoundedFormula α n) : sub (φ ⊓ ψ) σ = sub φ σ ⊓ sub ψ σ := rfl

@[simp]
theorem sub_sup (φ ψ : L.BoundedFormula α n) : sub (φ ⊔ ψ) σ = sub φ σ ⊔ sub ψ σ := rfl

@[simp]
theorem sub_iff (φ ψ : L.BoundedFormula α n) : sub (φ.iff ψ) σ = (sub φ σ).iff (sub ψ σ) := rfl

end sub

theorem up_var : up (var : α ⊕ Fin n → L.Term (α ⊕ Fin n)) = var :=
  funext_up (fun x => by simp) (by simp)

/-- The substitution that changes nothing. -/
@[simp]
theorem sub_var (φ : L.BoundedFormula α n) : sub φ var = φ := by
  induction φ with
  | falsum => rfl
  | equal => simp [sub, subst_var]
  | rel => simp [sub, subst_var]
  | imp _ _ ih ih' => simp [sub, ih, ih']
  | all _ ih => simp [sub, up_var, ih]

theorem liftTerm_subst (t : L.Term (α ⊕ Fin n)) (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) :
    (liftTerm t).subst (up σ) = liftTerm (t.subst σ) := by
  rw [liftTerm, liftTerm, subst_relabel, relabel_subst]
  congr 1
  funext x
  simp [liftTerm]

theorem up_comp (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) (τ : β ⊕ Fin m → L.Term (γ ⊕ Fin k)) :
    (fun x => (up σ x).subst (up τ)) = up fun x => (σ x).subst τ :=
  funext_up (fun x => by simp [liftTerm_subst]) (by simp)

/-- Two substitutions, one after the other. -/
theorem sub_sub (φ : L.BoundedFormula α n) (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m))
    (τ : β ⊕ Fin m → L.Term (γ ⊕ Fin k)) :
    sub (sub φ σ) τ = sub φ fun x => (σ x).subst τ := by
  induction φ generalizing m k with
  | falsum => rfl
  | equal => simp [sub, subst_subst]
  | rel => simp [sub, subst_subst]
  | imp _ _ ih ih' => simp [sub, ih, ih']
  | all _ ih => simp [sub, ih, up_comp]

theorem subst_congr [DecidableEq α] (t : L.Term (α ⊕ γ)) {σ τ : α ⊕ γ → L.Term β}
    (h : ∀ a ∈ t.varFinsetLeft, σ (.inl a) = τ (.inl a)) (h' : ∀ i, σ (.inr i) = τ (.inr i)) :
    t.subst σ = t.subst τ := by
  induction t with
  | var x => cases x with
    | inl a => exact h a (by simp)
    | inr i => exact h' i
  | func f ts ih =>
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    exact funext fun i => ih i fun a ha => h a (by simpa using ⟨i, ha⟩)

/-- Only the values at the free variables of the formula count, and those at the bound variables in
scope. -/
theorem sub_congr [DecidableEq α] (φ : L.BoundedFormula α n)
    {σ τ : α ⊕ Fin n → L.Term (β ⊕ Fin m)}
    (h : ∀ a ∈ φ.freeVarFinset, σ (.inl a) = τ (.inl a)) (h' : ∀ i, σ (.inr i) = τ (.inr i)) :
    sub φ σ = sub φ τ := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [sub]
    rw [subst_congr t₁ (fun a ha => h a (by simp [ha])) h',
      subst_congr t₂ (fun a ha => h a (by simp [ha])) h']
  | rel R ts =>
    simp only [sub]
    congr 1
    exact funext fun i => subst_congr _ (fun a ha => h a (by simpa using ⟨i, ha⟩)) h'
  | imp φ ψ ih ih' =>
    simp only [sub]
    rw [ih (fun a ha => h a (by simp [ha])) h', ih' (fun a ha => h a (by simp [ha])) h']
  | all φ ih =>
    simp only [sub]
    refine congrArg _ (ih (fun a ha => ?_) fun i => ?_)
    · rw [up_inl, up_inl, h a (by simpa using ha)]
    · induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [h']

/-! ### Special substitutions -/

/-- The formula `φ` with one more variable in scope, which does not occur in it. -/
def lift (φ : L.BoundedFormula α n) : L.BoundedFormula α (n + 1) :=
  sub φ fun x => var (Sum.map id Fin.castSucc x)

/-- The substitution that puts `t` for the last variable and keeps all others. -/
def single (t : L.Term (α ⊕ Fin n)) : α ⊕ Fin (n + 1) → L.Term (α ⊕ Fin n) :=
  Sum.elim (fun a => var (.inl a))
    (Fin.snoc (α := fun _ => L.Term (α ⊕ Fin n)) (fun i => var (.inr i)) t)

@[simp]
theorem single_map (t : L.Term (α ⊕ Fin n)) (x : α ⊕ Fin n) :
    single t (Sum.map id Fin.castSucc x) = var x := by
  rcases x with a | i <;> simp [single]

@[simp]
theorem single_last (t : L.Term (α ⊕ Fin n)) : single t (.inr (Fin.last n)) = t := by
  simp [single]

/-- The value at a bound variable, for computations with concrete formulas. -/
theorem single_inr (t : L.Term (α ⊕ Fin n)) (i : Fin (n + 1)) :
    single t (.inr i) = if h : i.val < n then var (.inr ⟨i, h⟩) else t := by
  simp only [single, Sum.elim_inr, Fin.snoc]
  rfl

@[simp]
theorem single_zero (t : L.Term (α ⊕ Fin 0)) : single t (.inr 0) = t :=
  single_last t

@[simp]
theorem liftTerm_subst_single (s t : L.Term (α ⊕ Fin n)) :
    (liftTerm s).subst (single t) = s := by
  rw [liftTerm, subst_relabel]
  conv_rhs => rw [← subst_var s]
  exact congrArg _ (funext (single_map t))

/-- The formula `φ` with the term `t` for its last variable. -/
def inst (φ : L.BoundedFormula α (n + 1)) (t : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  sub φ (single t)

/-- A sentence as a formula in the context `α ⊕ Fin n`. -/
def embed (φ : L.Sentence) : L.BoundedFormula α n :=
  sub φ (Sum.elim Empty.elim Fin.elim0)

@[simp]
theorem embed_sub (φ : L.Sentence) (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) :
    sub (embed φ) σ = embed φ := by
  rw [embed, sub_sub, embed]
  congr 1
  funext x
  rcases x with a | i
  · exact a.elim
  · exact i.elim0

@[simp]
theorem lift_embed (φ : L.Sentence) : lift (embed φ : L.BoundedFormula α n) = embed φ :=
  embed_sub ..

/-- A sentence is unchanged as a sentence. -/
@[simp]
theorem embed_eq_self (φ : L.Sentence) : (embed φ : L.Sentence) = φ := by
  conv_rhs => rw [← sub_var φ]
  rw [embed]
  congr 1
  funext x
  rcases x with a | i
  · exact a.elim
  · exact i.elim0

/-- A formula that does not contain the last variable does not depend on what is put for it. -/
theorem sub_lift (φ : L.BoundedFormula α n) (σ : α ⊕ Fin (n + 1) → L.Term (β ⊕ Fin m)) :
    sub (lift φ) σ = sub φ fun x => σ (Sum.map id Fin.castSucc x) := by
  rw [lift, sub_sub]; rfl

theorem lift_sub (φ : L.BoundedFormula α n) (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) :
    lift (sub φ σ) = sub (lift φ) (up σ) := by
  rw [sub_lift, lift, sub_sub]
  congr 1
  funext x
  rw [up_map, liftTerm, relabel_eq_subst]

/-- Substitution commutes with putting a term for the last variable. -/
theorem inst_sub (φ : L.BoundedFormula α (n + 1)) (t : L.Term (α ⊕ Fin n))
    (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) :
    sub (inst φ t) σ = inst (sub φ (up σ)) (t.subst σ) := by
  rw [inst, inst, sub_sub, sub_sub]
  exact congrArg _ (funext_up (fun x => by simp) (by simp))

/-- Putting a term for a variable that does not occur changes nothing. -/
@[simp]
theorem inst_lift (φ : L.BoundedFormula α n) (t : L.Term (α ⊕ Fin n)) :
    inst (lift φ) t = φ := by
  rw [inst, sub_lift]
  conv_rhs => rw [← sub_var φ]
  exact congrArg _ (funext (single_map t))

/-- If the bound variable of `∀ φ` is made different from the last variable in scope, and then
instantiated with that variable, the result is `φ`. -/
@[simp]
theorem inst_up_last (φ : L.BoundedFormula α (n + 1)) :
    inst (sub φ (up fun x => var (Sum.map id Fin.castSucc x))) (var (.inr (Fin.last n))) = φ := by
  rw [inst, sub_sub]
  conv_rhs => rw [← sub_var φ]
  exact congrArg _ (funext_up (fun x => by rw [up_map, liftTerm_subst_single]) (by simp))

/-! ### Truth -/

section Realize

variable {M : Type*} [L.Structure M]

/-- The value of a lifted term does not depend on the new variable. -/
theorem realize_liftTerm (t : L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) (a : M) :
    (liftTerm t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [liftTerm, Term.realize_relabel]
  congr 1
  funext x
  rcases x with a | i <;> simp

/-- **The substitution lemma.** -/
theorem realize_sub (φ : L.BoundedFormula α n) (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) (v : β → M)
    (xs : Fin m → M) : (sub φ σ).Realize v xs ↔
      φ.Realize (fun a => (σ (.inl a)).realize (Sum.elim v xs))
        fun i => (σ (.inr i)).realize (Sum.elim v xs) := by
  have key : ∀ {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) (xs : Fin m → M)
      (t : L.Term (α ⊕ Fin n)), (t.subst σ).realize (Sum.elim v xs) =
        t.realize (Sum.elim (fun a => (σ (.inl a)).realize (Sum.elim v xs))
          fun i => (σ (.inr i)).realize (Sum.elim v xs)) := by
    intro n m σ xs t
    rw [Term.realize_subst]
    congr 1
    funext x
    rcases x with a | i <;> rfl
  induction φ generalizing m with
  | falsum => rfl
  | equal => simp only [sub, BoundedFormula.Realize, key]
  | rel => simp only [sub, BoundedFormula.Realize, key]
  | imp _ _ ih ih' => simp only [sub, BoundedFormula.Realize, ih, ih']
  | all φ ih =>
    simp only [sub, BoundedFormula.Realize, ih]
    refine forall_congr' fun a => iff_of_eq ?_
    congr 1
    · funext b
      simp [realize_liftTerm]
    · funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [realize_liftTerm]

/-- The truth of a lifted formula does not depend on the new variable. -/
@[simp]
theorem realize_lift (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) (a : M) :
    (lift φ).Realize v (Fin.snoc xs a) ↔ φ.Realize v xs := by
  rw [lift, realize_sub]
  simp

/-- The instance `φ(t)` is true iff `φ` is true of the value of `t`. -/
@[simp]
theorem realize_inst (φ : L.BoundedFormula α (n + 1)) (t : L.Term (α ⊕ Fin n)) (v : α → M)
    (xs : Fin n → M) : (inst φ t).Realize v xs ↔
      φ.Realize v (Fin.snoc xs (t.realize (Sum.elim v xs))) := by
  rw [inst, realize_sub]
  refine iff_of_eq ?_
  congr 1
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [single]

/-- A sentence, read as a formula with variables, has the same truth value. -/
@[simp]
theorem realize_embed (φ : L.Sentence) (v : α → M) (xs : Fin n → M) :
    (embed φ).Realize v xs ↔ M ⊨ φ := by
  rw [embed, realize_sub, Sentence.Realize, Formula.Realize]
  exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))

end Realize

/-! ### Mathlib's operations -/

/-- Mathlib's `BoundedFormula.subst` is the substitution that changes only the free variables. -/
theorem sub_eq_subst (φ : L.BoundedFormula α n) (f : α → L.Term β) :
    φ.subst f = sub φ (Sum.elim (Term.relabel .inl ∘ f) (var ∘ .inr)) := by
  induction φ with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | imp _ _ ih ih' => exact congrArg₂ _ ih ih'
  | all φ ih =>
    refine congrArg _ (ih.trans (congrArg _ (funext_up (fun x => ?_) (by simp))))
    rcases x with a | i <;> simp [liftTerm, Function.comp_def]

end FirstOrderCompleteness
