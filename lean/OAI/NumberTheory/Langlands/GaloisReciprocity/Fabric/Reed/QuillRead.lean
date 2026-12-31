module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Quill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Thermal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Generic

/-!
# Quill reads and their occupation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

variable (c : Backdrop T)

abbrev letter (p : Profile c.sky.G) (X) := r.slot (inflate c.q p) X

def occ (p : Profile c.sky.G) (x : r.Pan X) :=
  (c.seat A).occ _ p (r.quill c x)

open Topology Filter
variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [T.ProductLaws] [r.M.R.IsDense] [r.M.R.FormComplete] [r.Stamped]
  [LevelSourceAPI] [LengthComplete B.R.G]
  {p v : Profile c.sky.G} {x : r.Pan X}

theorem mask (hx : r.Fits (inflate c.q p) x)
    {w : ℝ} (h : p.mass ≤ w) (hv : v ≤ p) :
    r.quill c x w ⊓ (c.seat A).slot (B.R.ofN X) w v =
      r.quill c (x ⊔ r.letter c v X) w := by
  induction w using real_cases with
  | neg w hn => exact (hn.not_ge (p.mass_nonneg.trans h)).elim
  | nonneg w =>
    have k := (r.fits_slot _ X).mono ((inflate_le c.q).mpr hv)
    rw [← r.quill_slot]
    exact (r.quill_sup c (by rwa [mass_inflate]) hx k).symm

theorem quill_le (hx : r.Fits (inflate c.q p) x)
    {w : ℝ} (h : 0 ≤ w) :
    r.quill c x w ≤ (c.seat A).slot (B.R.ofN X) w p := by
  have k := r.quill_anti c (r.woven_slot _ X) hx.woven hx.le w
  exact k.trans (r.quill_slot c p ⟨w,h⟩ X).le

variable [r.DL]

theorem read (hx : r.Fits (inflate c.q p) x) :
    (c.seat A).Read (B.R.ofN X) p (r.quill c x) where
  le_slot h := r.quill_le c hx (p.mass_nonneg.trans h.le)
  rad {q v w} _ hv h :=
    r.rad_quill c hx.woven q (w := ⟨v,p.mass_nonneg.trans hv.le⟩)
      (u := ⟨w,p.mass_nonneg.trans (hv.le.trans h)⟩) h
  split {w} hw s hs := by
    let a := p.restrict hs
    let b := p.restrict hs.compl
    have e : a ⊔ b = p := restrict_sup_compl p hs
    have q : x = (x ⊔ r.letter c a X) ⊓ (x ⊔ r.letter c b X) := by
      rw [letter, letter, ← r.shutters hx.woven, ← inflate_sup, e,
        sup_eq_left.mpr hx.le]
    have g := r.quill_inf c (hx.woven.sup (r.woven_slot (inflate c.q a) X))
      (hx.woven.sup (r.woven_slot (inflate c.q b) X))
    rw [← q] at g
    rw [r.mask c hx hw.le (le_sup_left.trans e.le),
      r.mask c hx hw.le (le_sup_right.trans e.le)]
    exact congrFun g.symm w

variable (L : (c.seat A).ReadLaw)
include L

theorem occ_mask (hx : r.Fits (inflate c.q p) x)
    {s : Set c.sky.Z} (hs : MeasurableSet s) :
    ((r.occ c p x).restrict hs).mass =
      (x ⊔ r.letter c (p.restrict hs) X).colen := by
  obtain ⟨w,hw⟩ : ∃ w : NNReal, p.mass < w := ⟨⟨_,add_nonneg p.mass_nonneg zero_le_one⟩,
    lt_add_one _⟩
  have le : p.restrict hs ≤ p := le_sup_left.trans (restrict_sup_compl p hs).le
  rw [occ, ← L.occupation _ (r.read c hx) w hw s hs,
    r.mask c hx hw.le le]
  exact r.rk_quill c (by rw [mass_inflate]; exact hw.le) (hx.sup (r.woven_slot _ _))

theorem mass_occ (hx : r.Fits (inflate c.q p) x) :
    (r.occ c p x).mass = x.colen := by
  have e (p : Profile c.sky.G) : p.restrict MeasurableSet.univ = p :=
    Profile.coe_injective (by simp)
  rw [← e (r.occ c p x), r.occ_mask c L hx, e, sup_eq_left.mpr hx.le]

theorem moment_occ (hx : r.Fits (inflate c.q p) x) :
    (r.occ c p x).moment = r.thermal x := by
  rw [← moment_cake, r.thermal_eq hx.le]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  rw [hot,r.occ_mask c L hx,heat,hot_inflate]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
