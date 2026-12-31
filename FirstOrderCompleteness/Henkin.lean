/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FirstOrderCompleteness.Calculus
public import Mathlib.ModelTheory.Encoding
public import Mathlib.ModelTheory.Quotients
public import Mathlib.Order.Zorn
public import Mathlib.Data.Finset.Max

/-!
# Henkin's construction

A consistent set of formulas has a model. The proof follows Henkin. The set is extended to one that
decides every formula and contains a witness for every quantifier, and the terms, up to provable
equality, are the elements of the model.

The witnesses are new free variables, not new constants. So the language does not change. The set of
new variables is `ℕ × K`, where the type `K` is large enough to index all formulas. The first
component is a rank: the witness for a formula has a higher rank than the variables in the formula.
This makes it possible to remove the assumptions about witnesses from a derivation one at a time.

* `IsHenkin T Δ`: the set `Δ` is consistent with `T`, decides all formulas and has witnesses.
* `IsHenkin.TermModel`: the terms modulo the equations in `Δ`.
* `IsHenkin.realize_iff`: the truth lemma. A formula is true in the term model iff it is in `Δ`.
* `exists_isMaximal`: Lindenbaum's lemma.
* `exists_isHenkin`: a consistent set has an extension with witnesses, in more variables.

## References

* L. Henkin, *The completeness of the first-order functional calculus*, Journal of Symbolic Logic 14
  (1949)
-/

@[expose] public section

universe u v w

namespace FirstOrderCompleteness

open FirstOrder FirstOrder.Language Set Cardinal

variable {L : Language.{u, v}} {T : L.Theory}

/-! ### Sets with witnesses, and their models -/

section Model

variable {β : Type w}

/-- A set `Δ` of formulas that is consistent with `T`, contains every formula or its negation, and
has witnesses: if `ψ` holds for a certain term, then it holds for everything. -/
structure IsHenkin (T : L.Theory) (Δ : Set (L.Formula β)) : Prop where
  /-- falsity cannot be derived -/
  consistent : ¬ Derives T Δ ⊥
  /-- every formula is decided -/
  mem_or_not_mem (φ : L.Formula β) : φ ∈ Δ ∨ φ.not ∈ Δ
  /-- every universal formula has a term that is a counterexample if there is one -/
  exists_witness (ψ : L.BoundedFormula β 1) :
    ∃ t : L.Term (β ⊕ Fin 0), inst ψ t ∈ Δ → ψ.all ∈ Δ

namespace IsHenkin

variable {Δ : Set (L.Formula β)} (hΔ : IsHenkin T Δ)

include hΔ

/-- A Henkin set is closed under derivations. -/
theorem mem_iff {φ : L.Formula β} : φ ∈ Δ ↔ Derives T Δ φ :=
  ⟨.hyp, fun h => (hΔ.mem_or_not_mem φ).resolve_right fun h' =>
    hΔ.consistent (.impE (.hyp h') h)⟩

/-- `φ → ψ` is in a Henkin set iff `ψ` is in it whenever `φ` is. -/
theorem imp_mem_iff {φ ψ : L.Formula β} : φ.imp ψ ∈ Δ ↔ (φ ∈ Δ → ψ ∈ Δ) := by
  refine ⟨fun h h' => hΔ.mem_iff.2 (.impE (.hyp h) (.hyp h')), fun h => hΔ.mem_iff.2 ?_⟩
  rcases hΔ.mem_or_not_mem φ with hφ | hφ
  · exact .impI (.hyp (mem_insert_of_mem _ (h hφ)))
  · exact .impI (.notE (.hyp (mem_insert_of_mem _ hφ)) (.hyp (mem_insert ..)))

/-- `∀ x, ψ` is in a Henkin set iff all instances of `ψ` are. -/
theorem all_mem_iff {ψ : L.BoundedFormula β 1} :
    ψ.all ∈ Δ ↔ ∀ t : L.Term (β ⊕ Fin 0), inst ψ t ∈ Δ := by
  refine ⟨fun h t => hΔ.mem_iff.2 (.allE (.hyp h) t), fun h => ?_⟩
  obtain ⟨t, ht⟩ := hΔ.exists_witness ψ
  exact ht (h t)

omit hΔ in
/-- Two terms are identified if `Δ` contains their equation. -/
def setoid (hΔ : IsHenkin T Δ) : Setoid (L.Term (β ⊕ Fin 0)) where
  r s t := s.bdEqual t ∈ Δ
  iseqv :=
    { refl := fun t => hΔ.mem_iff.2 (.eqI t)
      symm := fun h => hΔ.mem_iff.2 (.eq_symm (.hyp h))
      trans := fun h h' => hΔ.mem_iff.2 (.eq_trans (.hyp h) (.hyp h')) }

omit hΔ in
/-- The structure on the terms: functions build terms, and relations hold if `Δ` says so. -/
@[implicit_reducible]
def prestructure (hΔ : IsHenkin T Δ) : L.Prestructure hΔ.setoid where
  toStructure :=
    { funMap := fun f ts => func f ts
      RelMap := fun R ts => R.boundedFormula ts ∈ Δ }
  fun_equiv _ _ h := hΔ.mem_iff.2 (.eq_func _ fun i => .hyp (h i))
  rel_equiv _ _ h := propext
    ⟨fun h' => hΔ.mem_iff.2 (.rel_congr _ (fun i => .hyp (h i)) (.hyp h')),
      fun h' => hΔ.mem_iff.2 (.rel_congr _ (fun i => .eq_symm (.hyp (h i))) (.hyp h'))⟩

omit hΔ in
/-- The terms modulo the equations in `Δ`. -/
def TermModel (hΔ : IsHenkin T Δ) : Type max u w :=
  Quotient hΔ.setoid

omit hΔ in
/-- The element of the term model that a term stands for. -/
def TermModel.mk (hΔ : IsHenkin T Δ) (t : L.Term (β ⊕ Fin 0)) : hΔ.TermModel :=
  Quotient.mk hΔ.setoid t

/-- The symbols act on the classes of terms as they act on terms, and the relations are those that
are in `Δ`. -/
instance : L.Structure hΔ.TermModel :=
  letI := hΔ.prestructure
  quotientStructure (s := hΔ.setoid)

theorem funMap_mk {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term (β ⊕ Fin 0)) :
    Structure.funMap f (fun i => TermModel.mk hΔ (ts i)) = TermModel.mk hΔ (func f ts) :=
  letI := hΔ.prestructure
  funMap_quotient_mk' hΔ.setoid f ts

theorem relMap_mk {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (β ⊕ Fin 0)) :
    Structure.RelMap R (fun i => TermModel.mk hΔ (ts i)) ↔ R.boundedFormula ts ∈ Δ :=
  letI := hΔ.prestructure
  relMap_quotient_mk' hΔ.setoid R ts

theorem forall_mk {p : hΔ.TermModel → Prop} : (∀ x, p x) ↔ ∀ t, p (.mk hΔ t) :=
  (Quotient.mk_surjective (s := hΔ.setoid)).forall

/-- Two terms are the same element of the term model iff their equation is in `Δ`. -/
theorem mk_eq_mk {s t : L.Term (β ⊕ Fin 0)} :
    TermModel.mk hΔ s = TermModel.mk hΔ t ↔ s.bdEqual t ∈ Δ :=
  Quotient.eq (r := hΔ.setoid)

/-- In the term model a term denotes itself, if each variable stands for a term. -/
theorem realize_term {γ : Type*} (t : L.Term γ) (σ : γ → L.Term (β ⊕ Fin 0)) :
    t.realize (fun x => TermModel.mk hΔ (σ x)) = TermModel.mk hΔ (t.subst σ) := by
  induction t with
  | var => rfl
  | func f ts ih => simp only [Term.realize, ih, hΔ.funMap_mk, Term.subst]

/-- The truth lemma for formulas with bound variables in scope, which stand for terms. -/
theorem realize_iff_sub {n : ℕ} (φ : L.BoundedFormula β n)
    (σ : β ⊕ Fin n → L.Term (β ⊕ Fin 0)) :
    φ.Realize (fun b => TermModel.mk hΔ (σ (.inl b))) (fun i => TermModel.mk hΔ (σ (.inr i))) ↔
      sub φ σ ∈ Δ := by
  have elim : ∀ {n : ℕ} (σ : β ⊕ Fin n → L.Term (β ⊕ Fin 0)),
      Sum.elim (fun b => TermModel.mk hΔ (σ (.inl b))) (fun i => TermModel.mk hΔ (σ (.inr i))) =
        fun x => TermModel.mk hΔ (σ x) := by
    intro n σ
    funext x
    rcases x with b | i <;> rfl
  induction φ with
  | falsum => exact ⟨False.elim, fun h => hΔ.consistent (.hyp h)⟩
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize, elim, hΔ.realize_term, hΔ.mk_eq_mk]
    rfl
  | rel R ts =>
    simp only [BoundedFormula.Realize, elim, hΔ.realize_term, hΔ.relMap_mk]
    rfl
  | imp φ ψ ih ih' =>
    simp only [BoundedFormula.Realize, ih, ih']
    exact hΔ.imp_mem_iff.symm
  | @all n φ ih =>
    rw [sub, hΔ.all_mem_iff, BoundedFormula.Realize]
    refine hΔ.forall_mk.trans (forall_congr' fun t => ?_)
    let τ : β ⊕ Fin (n + 1) → L.Term (β ⊕ Fin 0) := fun x => (up σ x).subst (single t)
    have h := ih τ
    rw [show sub φ τ = inst (sub φ (up σ)) t from (sub_sub ..).symm] at h
    refine Iff.trans (iff_of_eq (congrArg₂ _ ?_ ?_)) h
    · funext b
      simp [τ]
    · funext i
      induction i using Fin.lastCases with
      | last => simp [τ]
      | cast i => simp [τ]

/-- **The truth lemma**: a formula is true in the term model, with every free variable standing for
itself, iff it is in the set. -/
theorem realize_iff (φ : L.Formula β) :
    φ.Realize (fun b => TermModel.mk hΔ (var (.inl b))) ↔ φ ∈ Δ := by
  have := hΔ.realize_iff_sub φ var
  rw [sub_var] at this
  rw [← this, Formula.Realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- The term model is a model of `T`. -/
theorem model : hΔ.TermModel ⊨ T := by
  refine (Theory.model_iff _).2 fun ψ hψ => ?_
  have h := (hΔ.realize_iff_sub (embed ψ : L.Formula β) var).2 (by
    rw [sub_var]; exact hΔ.mem_iff.2 (.ax hψ))
  exact (realize_embed ..).1 h

theorem nonempty : Nonempty hΔ.TermModel := by
  obtain ⟨t, -⟩ := hΔ.exists_witness ⊥
  exact ⟨.mk hΔ t⟩

end IsHenkin

end Model

/-! ### Extension to a maximal set -/

section Lindenbaum

variable {β : Type w} {n : ℕ}

/-- **Lindenbaum's lemma**: a consistent set of formulas has a consistent extension that decides
every formula. -/
theorem exists_isMaximal {Γ : Set (L.BoundedFormula β n)} (hΓ : ¬ Derives T Γ ⊥) :
    ∃ Δ, Γ ⊆ Δ ∧ ¬ Derives T Δ ⊥ ∧ ∀ φ, φ ∈ Δ ∨ φ.not ∈ Δ := by
  obtain ⟨Δ, hΔ, h⟩ := zorn_subset_nonempty {Δ | ¬ Derives T Δ ⊥} (by
    refine fun c hc hchain ⟨Δ₀, h₀⟩ => ⟨⋃₀ c, fun h => ?_, fun s => subset_sUnion_of_mem⟩
    obtain ⟨T₀, hT, Γ₀, h₁, -, f, h⟩ := Derives.exists_finite h
    obtain ⟨Δ, hΔ, h₂⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion
      ⟨Δ₀, h₀⟩ hchain.directedOn f h₁
    exact hc hΔ (h.weaken hT h₂)) Γ hΓ
  refine ⟨Δ, hΔ, h.prop, fun φ => or_iff_not_imp_left.2 fun hφ => ?_⟩
  by_contra hφ'
  have key : ∀ ψ ∉ Δ, Derives T (insert ψ Δ) ⊥ := fun ψ hψ => by
    by_contra hc
    exact hψ (h.le_of_ge hc (subset_insert ..) (mem_insert ..))
  exact h.prop (.byCases (key φ hφ) (key _ hφ'))

end Lindenbaum

/-! ### Witnesses -/

section Witness

/-- The assumption about a witness: if `ψ` holds for the variable `b`, then it holds for all. -/
def witnessAxiom {β : Type w} (ψ : L.BoundedFormula β 1) (b : β) : L.Formula β :=
  (inst ψ (var (.inl b))).imp ψ.all

/-- The substitution that puts a new bound variable for the free variable `b`. -/
def bind {β : Type w} [DecidableEq β] (b : β) : β ⊕ Fin 0 → L.Term (β ⊕ Fin 1) :=
  Sum.elim (fun a => if a = b then var (.inr 0) else var (.inl a)) Fin.elim0

private theorem eq_last (i : Fin (0 + 1)) : i = Fin.last 0 :=
  Subsingleton.elim (α := Fin 1) _ _

/-- An assumption about the witness `b` can be dropped if `b` does not occur in the rest. -/
theorem Derives.drop_witness {β : Type w} [DecidableEq β] {Γ : Set (L.Formula β)}
    {ψ : L.BoundedFormula β 1} {b : β} (hψ : b ∉ ψ.freeVarFinset)
    (hΓ : ∀ φ ∈ Γ, FirstOrderCompleteness.sub φ (bind b) = FirstOrderCompleteness.lift φ)
    (h : Derives T (insert (witnessAxiom ψ b) Γ) ⊥) : Derives T Γ ⊥ := by
  have h₁ : Derives T Γ (inst ψ (var (.inl b))) :=
    .raa (.impE (.impI (h.mono (by rw [insert_comm]; exact subset_insert ..)))
      (.impI (.notE (.hyp (mem_insert_of_mem _ (mem_insert ..))) (.hyp (mem_insert ..)))))
  have h₂ : Derives T Γ ψ.all := by
    refine .allI ?_
    have := h₁.sub (bind b)
    rw [image_congr hΓ] at this
    convert this using 1
    rw [inst, sub_sub]
    conv_lhs => rw [← sub_var ψ]
    refine sub_congr ψ (fun a ha => ?_) fun i => ?_
    · have : a ≠ b := fun h => hψ (h ▸ ha)
      simp [single, bind, this]
    · obtain rfl := eq_last i
      rw [single_last]
      simp [bind]
  exact .cut (.impI (h₂.mono (subset_insert ..))) h

variable {α : Type w} {n : ℕ}

/-- An upper bound for the number of formulas in the language `L` with free variables in `α`: the
largest of `ℵ₀`, the number of variables and the number of symbols. -/
noncomputable abbrev formulaCard (L : Language.{u, v}) (α : Type w) : Cardinal.{max u v w} :=
  max ℵ₀ (max (Cardinal.lift.{max u v} #α) (Cardinal.lift.{w} L.card))

/-- The variables of the term model: the old ones, and for every rank and every index a new one. -/
abbrev WitnessVar (L : Language.{u, v}) (α : Type w) (n : ℕ) : Type max u v w :=
  (α ⊕ Fin n) ⊕ ℕ × (formulaCard L α).out

theorem mk_witnessVar_le : #(WitnessVar L α n) ≤ formulaCard L α := by
  have h₀ : ℵ₀ ≤ formulaCard L α := le_max_left ..
  rw [mk_sum]
  refine add_le_of_le h₀ ?_ ?_
  · rw [mk_sum, lift_add]
    refine add_le_of_le h₀ ?_ ?_
    · rw [Cardinal.lift_lift]
      exact (congrFun Cardinal.lift_umax _).le.trans ((le_max_left ..).trans (le_max_right ..))
    · refine le_trans ?_ h₀
      simp
  · rw [mk_prod, mk_out, Cardinal.lift_id', Cardinal.lift_id', mk_nat, Cardinal.lift_aleph0]
    exact mul_le_of_le h₀ h₀ le_rfl

theorem nonempty_embedding :
    Nonempty (L.BoundedFormula (WitnessVar L α n) 1 ↪ (formulaCard L α).out) := by
  have h₀ : ℵ₀ ≤ formulaCard L α := le_max_left ..
  rw [← Cardinal.le_def, mk_out]
  refine (mk_le_of_injective (f := fun φ => (⟨1, φ⟩ : Σ k, L.BoundedFormula (WitnessVar L α n) k))
    sigma_mk_injective).trans (BoundedFormula.card_le.trans (max_le h₀ (add_le_of_le h₀ ?_ ?_)))
  · rw [Cardinal.lift_id']
    exact mk_witnessVar_le
  · exact (congrFun Cardinal.lift_umax _).le.trans ((le_max_right ..).trans (le_max_right ..))

/-- The old variables among the variables of the term model. -/
def old (x : α ⊕ Fin n) : L.Term (WitnessVar L α n ⊕ Fin 0) :=
  var (.inl (.inl x))

/-- The rank of a variable. Old variables have rank 0. -/
def rank : WitnessVar L α n → ℕ :=
  Sum.elim (fun _ => 0) Prod.fst

/-- **Henkin's extension**: a consistent set of formulas is contained, after a renaming of its
variables, in a set with witnesses. -/
theorem exists_isHenkin {Γ : Set (L.BoundedFormula α n)} (hΓ : ¬ Derives T Γ ⊥) :
    ∃ Δ : Set (L.Formula (WitnessVar L α n)), IsHenkin T Δ ∧ ∀ φ ∈ Γ, sub φ old ∈ Δ := by
  classical
  obtain ⟨e⟩ := nonempty_embedding (L := L) (α := α) (n := n)
  let r (ψ : L.BoundedFormula (WitnessVar L α n) 1) : ℕ := ψ.freeVarFinset.sup rank + 1
  let b (ψ : L.BoundedFormula (WitnessVar L α n) 1) : WitnessVar L α n := .inr (r ψ, e ψ)
  have hr {ψ : L.BoundedFormula (WitnessVar L α n) 1} {a} (ha : a ∈ ψ.freeVarFinset) :
      rank a < r ψ := Nat.lt_succ_of_le (Finset.le_sup (f := rank) ha)
  have hb (ψ : L.BoundedFormula (WitnessVar L α n) 1) : rank (b ψ) = r ψ := rfl
  -- finitely many assumptions about witnesses can be dropped, the highest rank first
  have key : ∀ F : Finset (L.BoundedFormula (WitnessVar L α n) 1), ¬ Derives T
      ((fun ψ => witnessAxiom ψ (b ψ)) '' ↑F ∪ (fun φ => sub φ old) '' Γ) ⊥ := by
    intro F
    induction F using Finset.induction_on_max_value r with
    | empty =>
      intro h
      refine hΓ (.fresh ?_)
      have := h.sub (Sum.elim (Sum.elim (fun x => var (Sum.map id Fin.castSucc x))
        fun _ => var (.inr (Fin.last n))) Fin.elim0 :
          WitnessVar L α n ⊕ Fin 0 → L.Term (α ⊕ Fin (n + 1)))
      simp only [Finset.coe_empty, image_empty, empty_union, image_image, sub_sub] at this
      exact this
    | insert ψ F hψ hmax ih =>
      intro h
      rw [Finset.coe_insert, image_insert_eq, insert_union] at h
      refine ih (h.drop_witness (fun hm => absurd (hr hm) (by rw [hb]; exact lt_irrefl _)) ?_)
      rintro _ (⟨χ, hχ, rfl⟩ | ⟨φ, -, rfl⟩)
      · have hne : ∀ a ∈ χ.freeVarFinset, a ≠ b ψ := fun a ha h =>
          absurd (hr ha) (by rw [h, hb]; exact not_lt.2 (hmax χ hχ))
        have hne' : b χ ≠ b ψ := fun h => by
          have : χ = ψ := e.injective (congrArg Prod.snd (Sum.inr_injective h))
          exact hψ (this ▸ hχ)
        simp only [witnessAxiom, sub_imp, sub_all, lift]
        refine congrArg₂ _ ?_ (congrArg _ (sub_congr _ (fun a ha => ?_) fun i => ?_))
        · rw [inst, sub_sub, sub_sub]
          refine sub_congr _ (fun a ha => ?_) fun i => ?_
          · simp [single, bind, hne a ha]
          · obtain rfl := eq_last i
            rw [single_last]
            simp [bind, hne']
        · simp [bind, hne a ha]
        · obtain rfl := eq_last i
          rw [up_last, up_last]
      · simp only [lift, sub_sub]
        exact congrArg _ (funext fun x => by simp [old, bind, b])
  have hcons : ¬ Derives T
      ((fun ψ => witnessAxiom ψ (b ψ)) '' univ ∪ (fun φ => sub φ old) '' Γ) ⊥ := by
    intro h
    obtain ⟨T₀, hT, Γ₀, hΓ₀, -, f, h⟩ := h.exists_finite
    obtain ⟨F, -, hF, hF'⟩ := exists_subset_image_finite_and.1
      ⟨Γ₀ ∩ (fun ψ => witnessAxiom ψ (b ψ)) '' univ, inter_subset_right, f.inter_of_left _, rfl⟩
    refine key hF.toFinset (h.weaken hT fun φ hφ => ?_)
    rcases hΓ₀ hφ with h | h
    · exact .inl (by rw [hF.coe_toFinset, ← hF']; exact ⟨hφ, h⟩)
    · exact .inr h
  obtain ⟨Δ, hΔ, h₁, h₂⟩ := exists_isMaximal hcons
  refine ⟨Δ, ⟨h₁, h₂, fun ψ => ⟨var (.inl (b ψ)), fun h => ?_⟩⟩,
    fun φ hφ => hΔ (.inr (mem_image_of_mem _ hφ))⟩
  refine (h₂ _).resolve_right fun h' => h₁ (.impE (.hyp h') (.impE (.hyp (hΔ (.inl ?_))) (.hyp h)))
  exact mem_image_of_mem _ (mem_univ ψ)

end Witness

end FirstOrderCompleteness
