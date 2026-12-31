module

public import OAI.NumberTheory.Langlands.LatticeModifications.BrocadeInvoice

/-! # Market coupons without the final scale -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Wall AG
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {g : Rise l Unit} {D : Diadem g}

def Separate : Prop :=
  ∀ {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
    {C : M.Crop} {d} (_ : M.Day d) (_ : C.Honest)
    {e f : VDivR M.param} (_ : e.Eff) (_ : f.Eff),
    Disjoint (M.supp e) (M.supp f) → ∀ t L (z : ℝ),
      C.delta t L 0 (z • (e+f)) =
      C.delta t L 0 (z • e) + C.delta t L 0 (z • f)

def Backed (k : Crown D) (κ : ℝ) (x : S.clock.Pigment → ℝ) (y : ℝ) : Prop :=
  k.province.O.wide x ∧ (g.shape g.base).Backs κ (g.cloth x) y

variable (k : Crown D) {m : Brocade (g.shape g.base)} {c : m.Seal D.A.D} {n : ℕ+}
  (o : g.Ordinary) (t : m.Trade D.A c n)
  {x : S.clock.Pigment → ℝ} {y : ℝ} {U V : Set D.A.D.Stone}

include o t

lemma coupon_live (h : Backed k m.aperture x y) (u : D.A.D.Coin U) :
    k.province.O.Live x (y • k.coupon m c n U) := by
  obtain ⟨X,e,p⟩ := t.issue u
  have a := k.ordinary o X
  rw [k.coupon_eq t a p]
  exact ⟨h.1,
    ((k.valid_fee g.one X a e).mpr (t.eff p).effective).smul h.2.1,
    (k.weak g.one ..).mpr ⟨X,a,y • e,map_smul ..,by
      rw [k.price_cloth o,map_smul]
      exact h.2.fund (fun _ ↦ k.epoch.body.width X.cell) t.pos (t.fund p)⟩⟩

lemma coupon_pay (sep : Separate) (u : D.A.D.Coin U) (v : D.A.D.Coin V) (d : Disjoint U V) :
    k.province.O.pay x (y • k.coupon m c n (U ∪ V)) =
    k.province.O.pay x (y • k.coupon m c n U) + k.province.O.pay x (y • k.coupon m c n V) := by
  obtain ⟨X,e,p⟩ := t.issue u
  obtain ⟨Y,f,q⟩ := t.issue v
  obtain ⟨Z,⟨a⟩,⟨b⟩⟩ := k.epoch.armed.upper X Y
  have hp := t.up a p
  have hq := t.up b q
  have h := k.ordinary o Z
  rw [k.coupon_eq t h hp, k.coupon_eq t h hq, k.coupon_eq t h (t.union hp hq d),
    ← map_smul, ← map_smul, ← map_smul (k.fee Z h),
    k.pay g.one, k.pay g.one, k.pay g.one]
  exact sep (k.day Z) (k.crop_honest Z) (t.eff hp) (t.eff hq) (t.apart hp hq d) _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
