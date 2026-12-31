module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.QuillRead
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Valid
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps

/-!
# An account in normalized ink
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  (r : Reed A) [r.Valid] {X : B.R.N}

variable (c : Backdrop T)

open _root_.MeasureTheory Filter Topology

/-- The ink is the deck's normalized read for this slot panel,
i.e. the quill, blanked out at non-broad widths. -/
structure Trail (p : Profile c.sky.G) (x : r.Pan X)
    (u : (c.seat A).Ink (B.R.ofN X)) : Prop where
  fits : r.Fits (inflate c.q p) x
  eq {w} (hw : p.mass < w) : u w = r.quill c x w
  bot {w} (hw : w ≤ p.mass) : u w = ⊥

variable {r c} {p v : Profile c.sky.G} {x y : r.Pan X} {u u' : (c.seat A).Ink (B.R.ofN X)}

namespace Trail

theorem normal (hx : r.Trail c p x u) : (c.seat A).Normal _ p u :=
  ⟨(r.read _ hx.fits).congr (fun _ h => (hx.eq h).symm), hx.bot⟩

theorem sup (hx : r.Trail c p x u) (hy : r.Trail c p y u') :
    r.Trail c p (x ⊔ y) (u ⊓ u') where
  fits := hx.fits.sup hy.fits.woven
  eq {w} hw := by
    lift w to NNReal using p.mass_nonneg.trans hw.le
    rw [r.quill_sup _ (by simpa using hw.le) hx.fits hy.fits,
      Pi.inf_apply, hx.eq hw, hy.eq hw]
  bot hw := by rw [Pi.inf_apply, hx.bot hw, bot_inf_eq]

theorem inf (hx : r.Trail c p x u) (hy : r.Trail c p y u') :
    r.Trail c p (x ⊓ y) (u ⊔ u') where
  fits := hx.fits.inf hy.fits
  eq hw := by rw [r.quill_inf _ hx.fits.woven hy.fits.woven,
    Pi.sup_apply, Pi.sup_apply, hx.eq hw, hy.eq hw]
  bot hw := by rw [Pi.sup_apply, hx.bot hw, hy.bot hw, sup_idem]

variable {w : ℝ}

theorem gap_eq (hx : r.Trail c p x u) (hy : r.Trail c p y u') (hw : p.mass < w) :
    gap (u w) (u' w) = gap y x := by
  lift w to NNReal using p.mass_nonneg.trans hw.le
  rw [hx.eq hw, hy.eq hw, r.gap_quill _ _ hx.fits.woven hy.fits.woven,
    r.gap_stamp (by simpa using hw.le) hy.fits hx.fits]

theorem dist_eq (hx : r.Trail c p x u) (hy : r.Trail c p y u') (hw : p.mass < w) :
    dist (u w) (u' w) = dist x y := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist,
    hx.gap_eq hy hw, hy.gap_eq hx hw, add_comm]

theorem eq_of (hx : r.Trail c p x u) (hy : r.Trail c p y u') (hw : p.mass < w)
    (e : u w = u' w) : x = y := dist_eq_zero.mp (by rw [← hx.dist_eq hy hw,e,dist_self])

theorem unique (hx : r.Trail c p x u) (hy : r.Trail c p y u) : x = y :=
  hx.eq_of hy (lt_add_one _) rfl

end Trail

omit [Kit] [B.Valid] [House T] in
theorem inflate_le_ae (h : p.toFun ≤ᵐ[c.sky.κ] v) :
    (inflate c.q p).toFun ≤ᵐ[TimeGroup.kappa T.K] inflate c.q v := by
  rw [← Profile.mass_sub_eq_zero_iff, ← inflate_sub, mass_inflate, Profile.mass_sub_eq_zero_iff]
  exact h

omit [House T] [Loft A] [r.Valid] in
theorem letter_anti (h : p.toFun ≤ᵐ[c.sky.κ] v) :
    r.letter c v X ≤ r.letter c p X :=
  r.L.slot_ae_anti _ (inflate_le_ae h)

variable [c.Valid]

omit [House T] in
theorem facts (c : Backdrop T) [c.Valid] (A : T.Atlas) [Loft A] :
    (c.seat A).Laws := Seat.RawAPI.laws (c.seat_valid A)

namespace Trail

variable {w : ℝ}

theorem of_eq (hu : (c.seat A).Normal _ p u) (hx : r.Fits (inflate c.q p) x)
    (hw : p.mass < w) (e : u w = r.quill c x w) : r.Trail c p x u :=
  ⟨hx, fun hw' => ((facts c A).read_eq_iff hu.read (r.read _ hx) hw hw').mp e, hu.bot⟩

theorem exists_ink (hx : r.Fits (inflate c.q p) x) :
    ∃ u, r.Trail c p x u :=
  have Q := r.read c hx
  have hw := lt_add_one p.mass
  ⟨_, of_eq ((facts c A).resize _ Q) hx hw
    ((facts c A).resize_eq _ Q (max_lt hw hw))⟩

theorem into (hx : r.Trail c p x u) (pv : p.toFun ≤ᵐ[c.sky.κ] v) :
    r.Trail c v x ((c.seat A).resize _ v u) := by
  have F := facts c A
  have hu := F.read_widen pv hx.normal.read
  have hw := lt_add_one v.mass
  refine of_eq (F.resize _ hu) ⟨hx.fits.woven, (letter_anti pv).trans hx.fits.le⟩ hw ?_
  rw [F.resize_eq _ hu (max_lt hw hw), hx.eq ((Side.low.mass_mono pv).trans_lt hw)]

theorem crop (hx : r.Trail c p x u) (vp : v.toFun ≤ᵐ[c.sky.κ] p) :
    r.Trail c v (x ⊔ r.letter c v X) ((c.seat A).crop _ v u) := by
  obtain ⟨w,hw⟩ := exists_gt p.mass
  lift w to NNReal using p.mass_nonneg.trans hw.le
  have vw := (Side.low.mass_mono vp).trans_lt hw
  have F := facts c A
  have W : r.Woven (r.letter c v X) := r.woven_slot _ _
  have V : r.Fits (inflate c.q p) (r.letter c v X) := ⟨W, letter_anti vp⟩
  refine of_eq (F.crop hx.normal.read v) ⟨hx.fits.woven.sup W, le_sup_right⟩ vw ?_
  rw [F.crop_eq' hx.normal.read vp hw,hx.eq hw,
    r.quill_sup c (by simpa using hw.le) hx.fits V]
  rw [letter, quill_slot]

theorem occ_eq (hx : r.Trail c p x u) :
    ((c.seat A).occ _ p u).toFun =ᵐ[c.sky.κ] r.occ c p x :=
  (facts c A).occ_congr hx.normal.read (r.read c hx.fits) (lt_add_one _) (hx.eq (lt_add_one _))

theorem limit {a : ℕ → r.Pan X} {b : ℕ → (c.seat A).Ink (B.R.ofN X)}
    (ha : ∀ n, r.Trail c p (a n) (b n)) (hu : (c.seat A).Normal _ p u)
    (hw : p.mass < w) (l : Tendsto (fun n => b n w) atTop (𝓝 (u w))) :
    ∃ x, r.Trail c p x u ∧ Tendsto a atTop (𝓝 x) := by
  have h : CauchySeq a :=
    cauchySeq_iff_tendsto_dist_atTop_0.mpr
      ((cauchySeq_iff_tendsto_dist_atTop_0.mp l.cauchySeq).congr
        (fun _ => (ha _).dist_eq (ha _) hw))
  obtain ⟨x,lx⟩ := cauchySeq_tendsto_of_complete h
  have hx : r.Fits (inflate c.q p) x :=
    (r.isClosed_fits _).mem_of_tendsto lx (Eventually.of_forall (fun n => (ha n).fits))
  refine ⟨x, of_eq hu hx hw ?_, lx⟩
  exact tendsto_nhds_unique (l.congr (fun n => (ha n).eq hw))
    (r.tendsto_quill c lx hx.woven (fun n => (ha n).fits.woven) w)

end Trail
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
