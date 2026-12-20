module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Budget
public import OAI.NumberTheory.RankCircuits.DeskTheory.Credit
public import OAI.NumberTheory.RankCircuits.DeskTheory.Ready

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}


/-- Packaged Ready reel. Our desks. -/
structure Station (C : Costs S K) (α : Type) where
  Ω : Type
  [fin : Finite Ω]
  [inh : Nonempty Ω]
  reel : Reel C Ω α
  ready : reel.Ready

attribute [instance] Station.fin Station.inh

lemma Station.finite (x : Station C α) : Finite α :=
  Finite.of_surjective _ x.ready.onto

lemma Station.nonempty (x : Station C α) : Nonempty α :=
  Nonempty.map x.reel.port inferInstance

abbrev Reel.Ready.box [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} (hx : x.Ready) : Station C α :=
  ⟨Ω, x, hx⟩

/-- Desk with alphabet. -/
structure Bundle (C : Costs S K) where
  α : Type
  st : Station C α

namespace Bundle

def prod (x y : Bundle C) : Bundle C :=
  ⟨_, (x.st.ready.prod y.st.ready).box⟩

instance : Setoid (Bundle C) where
  r x y := ∃ e E, x.st.reel.Iso y.st.reel e E
  iseqv :=
    ⟨fun _ => ⟨_, _, Reel.Iso.refl _⟩,
     by rintro _ _ ⟨_,_,h⟩; exact ⟨_, _, h.symm⟩,
     by rintro _ _ _ ⟨_,_,h⟩ ⟨_,_,g⟩; exact ⟨_, _, h.trans g⟩⟩

end Bundle

def Classes (C : Costs S K) := Quotient (α := Bundle C) inferInstance

namespace Classes

def mk (b : Bundle C) : Classes C := Quotient.mk' b

lemma exists_rep (t : Classes C) : ∃ b, mk b = t := Quotient.exists_rep _

lemma congr {x y : Bundle C} {e E} (i : x.st.reel.Iso y.st.reel e E) :
    mk x = mk y := Quotient.sound ⟨_,_,i⟩

instance : Zero (Classes C) := ⟨mk ⟨_,Reel.ready_unit.box⟩⟩
instance : Add (Classes C) :=
  ⟨Quotient.map₂ Bundle.prod (by
    rintro _ _ ⟨_,_,h⟩ _ _ ⟨_,_,k⟩
    exact ⟨_,_,h.prod k⟩)⟩

lemma zero_eq : (0 : Classes C) = mk ⟨_,Reel.ready_unit.box⟩ := rfl
lemma add_eq (x y : Bundle C) : mk x + mk y = mk (x.prod y) := rfl

lemma comm (a b : Classes C) : a + b = b + a := by
  obtain ⟨x,rfl⟩ := exists_rep a
  obtain ⟨y,rfl⟩ := exists_rep b
  rw [add_eq, add_eq]
  exact congr (Reel.prod_comm_iso x.st.reel y.st.reel)

lemma ident (a : Classes C) : a + 0 = a := by
  obtain ⟨x,rfl⟩ := exists_rep a
  rw [zero_eq, add_eq]
  exact congr (Reel.prod_unit_iso x.st.reel)

instance : AddCommMonoid (Classes C) where
  add_zero := ident
  add_comm := comm
  zero_add _ := (comm ..).trans (ident _)
  add_assoc a b c := by
    obtain ⟨x,rfl⟩ := exists_rep a
    obtain ⟨y,rfl⟩ := exists_rep b
    obtain ⟨z,rfl⟩ := exists_rep c
    simp only [add_eq]
    exact congr (Reel.prod_assoc_iso x.st.reel y.st.reel z.st.reel)
  nsmul := nsmulRec

def budget : Classes C → ℝ :=
  Quotient.lift (fun x : Bundle C => x.st.reel.budget) (by
    rintro x y ⟨_,_,i⟩
    exact i.budget y.st.ready.roll)

lemma budget_nonneg (a : Classes C) : 0 ≤ a.budget := by
  obtain ⟨x,rfl⟩ := exists_rep a
  exact x.st.ready.roll.budget_nonneg

def cap : Classes C → ℝ :=
  (Credit.exists_credit budget_nonneg).choose

lemma credit : Credit (budget (C := C)) cap :=
  (Credit.exists_credit budget_nonneg).choose_spec

end Classes

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config S K α}

namespace Ready

def cls (hx : x.Ready) : Classes C := Classes.mk ⟨_,hx.box⟩

lemma unit_cls : (ready_unit (C := C)).cls = 0 := rfl
lemma prod_cls (hx : x.Ready) (hy : y.Ready) :
    (hx.prod hy).cls = hx.cls + hy.cls := rfl

lemma iso_cls (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) :
    hx.cls = hy.cls := Classes.congr i

lemma cls_budget (hx : x.Ready) : hx.cls.budget = x.budget := rfl

/-- Height credit. -/
def cap (hx : x.Ready) := hx.cls.cap

lemma cap_nonneg (hx : x.Ready) : 0 ≤ hx.cap := Classes.credit.nonneg _

lemma cap_le (hx : x.Ready) : hx.cap ≤ x.budget :=
  (Classes.credit.le _).trans hx.cls_budget.le

lemma cap_prod (hx : x.Ready) (hy : y.Ready) : hx.cap + hy.cap ≤ (hx.prod hy).cap := by
  unfold cap
  rw [prod_cls]
  exact Classes.credit.add _ _

lemma cap_iso (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) : hx.cap = hy.cap :=
  congrArg Classes.cap (iso_cls hx hy i)

lemma cap_mono (hx : x.Ready) (hy : y.Ready)
    (h : ∀ {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] (z : Reel C Ω₁ γ),
      z.Ready → (x.prod z).budget ≤ (y.prod z).budget) :
    hx.cap ≤ hy.cap := by
  apply Classes.credit.mono
  intro t
  obtain ⟨z,rfl⟩ := Classes.exists_rep t
  change (hx.cls + z.st.ready.cls).budget ≤ (hy.cls + z.st.ready.cls).budget
  rw [← prod_cls, ← prod_cls, cls_budget, cls_budget]
  exact h _ z.st.ready

/-- Height. -/
def ht (hx : x.Ready) := x.pot 0 - hx.cap

lemma ht_nonneg (hx : x.Ready) : 0 ≤ hx.ht :=
  sub_nonneg.mpr (hx.cap_le.trans (hx.roll.budget_le good_zero))

lemma ht_prod (hx : x.Ready) (hy : y.Ready) : (hx.prod hy).ht ≤ hx.ht + hy.ht := by
  unfold ht
  rw [hx.roll.pot_prod hy.roll, ← add_sub_add_comm]
  exact sub_le_sub le_rfl (hx.cap_prod hy)

lemma ht_iso (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) : hx.ht = hy.ht := by
  unfold ht; rw [i.pot hy.roll, cap_iso hx hy i]

lemma tight (hx : x.Ready) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (z : Bundle C), 0 < n ∧
      (n • hx.cls + z.st.ready.cls).budget < n * (hx.cap + ε) + z.st.ready.cap := by
  obtain ⟨n,t,p,h⟩ := Classes.credit.tight hx.cls ε hε
  obtain ⟨z,rfl⟩ := Classes.exists_rep t
  exact ⟨n,z,p,h⟩

end Ready
end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
