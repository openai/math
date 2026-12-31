module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Alignment
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Nib
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Marginal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ApertureLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic

/-!
# Prime chamber valuation on transported aperture cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  (c : Backdrop T) (A : T.Atlas) [A.Valid] {X : B.R.N}

open Filter TimeGroup Seat

variable {w : NNReal}

abbrev smudge (q : PPoint B.P) (d : ℝ) (x : Vial A w X) :=
  (c.seat A).sp (B.R.ofN X) w q.1 (-d) 0 (nib c A x)

section
variable [RankQuotients.{0}] (q : PPoint B.P) (d : ℝ)

theorem gap_sp (x y : Vial A w X) :
    gap ((T.unaryPrimeRead q d).sp x) ((T.unaryPrimeRead q d).sp y) =
      q.2.gap (smudge c A q d x).ofDual (smudge c A q d y).ofDual :=
  (q.2.Q (-d) 0).gap_app (X := B.R.nInclT (A.tapeWire w ⊗ₒ X))
    (smudge c A q d x).ofDual (smudge c A q d y).ofDual

theorem le_sp (x y : Vial A w X) :
    (T.unaryPrimeRead q d).sp x ≤ (T.unaryPrimeRead q d).sp y ↔
      q.2.ele (smudge c A q d y) (smudge c A q d x) := by
  rw [← gap_eq_zero, gap_sp c A, q.2.ele_iff]

theorem glint_sp (x y : Vial A w X) :
    gap ⊤ ((T.unaryPrimeRead q d).sp x ⊔ (T.unaryPrimeRead q d).sp y) =
      q.2.elength (smudge c A q d x ⊓ smudge c A q d y) := by
  rw [q.2.elength_eq_gap]
  let a := (smudge c A q d x).ofDual
  let b := (smudge c A q d y).ofDual
  have h := (q.2.Q (-d) 0).gap_app (X := B.R.nInclT (A.tapeWire w ⊗ₒ X))
    ⊤ (a ⊔ b)
  erw [RawPP.Hom.app_top, RawPP.Hom.app_sup] at h
  exact h

end

def Echo (x : Vial A w X) (p v : Profile c.sky.G) : Prop :=
  ∃ m : (c.seat A).Ink (B.R.ofN X),
    m w = nib c A x ∧ (c.seat A).Marginal _ p m ∧
    ((c.seat A).occ _ p m).toFun =ᵐ[c.sky.κ] v.toFun

def Advert (x : Vial A w X) (p v : Profile c.sky.G) : Prop :=
  ∀ h : T.Z, Echo c A (T.D.action.act h x) (p.right (π c h)) (v.right (π c h))

section
variable {c A} {q : PPoint B.P} {j : ℤ} {p v f : Profile c.sky.G}

theorem echo_eq {x : Vial A w X}
    (hx : Echo c A x p v) (hq : q.1 ∈ c.m.retained)
    (ht : Twin c.sky q.1 j p f) (hw : p.mass + f.mass < w)
    {d : ℝ} (hd : (c.seat A).Tall q.1 j q.2 p f d) :
    q.2.elength (smudge c A q d x ⊓
      (c.seat A).aper (B.R.ofN X) w q.1 (-d) 0 f) =
      (c.seat A).contact q.1 j q.2 v f := by
  obtain ⟨m,e,h,hv⟩ := hx
  rw [smudge, ← e]
  exact (h hq ht hw (by simpa using hd)).trans
    ((c.seat A).contact_congr _ _ _ hv .rfl)

end

abbrev dayshift (z : T.Z) (i : PIndex B.P) (b : Bool) :=
  liftAt (c.seat A) b i.2.1 i.2.2 (π c z)

def tick (o : Orb T) (i : PIndex B.P) :=
  π c (o.α i) = c.m.alpha i.2.1 i.2.2

variable {c A} {i : PIndex B.P} {o : Orb T} {p v f : Profile c.sky.G}

omit [B.R.NeutralTensor] in
theorem right_dayshift (A : T.Atlas) (hi : tick c o i) (z : T.Z) (b : Bool) (p : Profile c.sky.G) :
    p.right (π c (drift b z (o.α i))) = dayshift c A z i b p := by
  change _ = p.right (drift b (π c z) (c.m.alpha i.2.1 i.2.2))
  unfold tick at hi
  rw [← hi]
  cases b <;> simp [drift]

theorem advert_travel {x : Vial A w X} (hx : Advert c A x p v)
    (hi : tick c o i) (z : T.Z) (b : Bool) :
    Echo c A (travel o z i b x) (dayshift c A z i b p) (dayshift c A z i b v) := by
  rw [← right_dayshift A hi, ← right_dayshift A hi]
  exact hx _

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]

abbrev gold (c : Backdrop T) (A : T.Atlas) [A.Valid] (w : NNReal) (p : Profile c.sky.G) (X) :=
  tint A w (puff c p) X

theorem smudge_gold (A : T.Atlas) [A.Valid] [T.ProductLaws] [LengthComplete B.R.G]
    (hi : tick c o i) (w : NNReal) (p : Profile c.sky.G) (X) (z : T.Z) (b : Bool) (d : ℝ) :
    smudge c A i.2 d (travel o z i b (gold c A w p X)) =
      (c.seat A).aper (B.R.ofN X) w i.2.1 (-d) 0 (dayshift c A z i b p) := by
  rw [smudge, travel,gold,puff,nib_act_tint, ← right_dayshift A hi]
  rfl

variable [HaveUnaryGerm] [T.ProductLaws] [LengthComplete B.R.G]
    (s : Reed A) {z : T.Z} {b : Bool} {d : ℝ}

theorem deep_ray {x : Vial A w X} (ho : Aligned o c)
    (hx : Advert c A x p v) (hw : p.mass + f.mass < w)
    (hd : Deep b p f (π c z) d) :
    gap ⊤ ((s.diag z d).sp (s.sojourn b x) ⊔
      (s.diag z d).sp (s.sojourn (!b) (gold c A w f X))) =
      gleam b v f (π c z) := by
  refine s.glint_of_travel o z d b x (gold c A w f X) ?_
  filter_upwards [ho, o.γ.tendsto_prime.eventually (twin_flash (c.seat A) b (π c z) p f)]
    with i hi ht
  rw [stageRead, glint_sp c A, smudge_gold A hi.2]
  have e := advert_travel hx hi.2 z b
  have mw : (dayshift c A z i b p).mass + (dayshift c A z i (!b) f).mass < w := by
    simpa only [dayshift,liftAt,Profile.mass_right] using hw
  have hi' := echo_eq (q := i.2) e hi.1 (ht _) mw (tall_flash _ _ _ _ _ hd)
  exact hi'.trans (contact_flash ..)

theorem buried_le (ho : Aligned o c) (hw : p.mass + f.mass < w)
    (law : (c.seat A).ApertureLaw) (hd : Buried b p f (π c z) d) (X) :
    (s.diag z d).sp (s.sojourn b (gold c A w p X)) ≤
      (s.diag z d).sp (s.sojourn (!b) (gold c A w f X)) := by
  refine s.le_of_travel o _ _ _ _ _ ?_
  filter_upwards [ho, o.γ.tendsto_prime.eventually (twin_flash (c.seat A) (!b) (π c z) f p)]
    with i hi ht
  rw [Bool.not_not] at ht
  rw [stageRead, le_sp c A, smudge_gold A hi.2, smudge_gold A hi.2]
  refine law.cross _ hi.1 (ht _) ?_ ?_
  · rw [add_comm]
    simpa only [dayshift,liftAt,Profile.mass_right] using hw.le
  · rw [zero_sub, neg_neg]
    exact cross_flash _ _ _ _ _ hd

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
