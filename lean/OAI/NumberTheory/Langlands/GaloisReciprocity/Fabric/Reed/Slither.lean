module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Gloss
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.QuillRead
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kin
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps

/-!
# Horizontal transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

def Shift (z : T.Z) (x y : r.Pan X) : Prop :=
  ∀ w : NNReal, T.actAt r.x z (r.stamp w x) = r.stamp w y

open Filter _root_.Topology

variable {p : Profile T.K} {z : T.Z} {x y : r.Pan X}
  {q : LieQuotient T.K}

omit [A.Valid] in
theorem slide_local (z : T.Z) {m : Motif T X} (hm : Permitted q ⊤ m) :
    r.Local q (r.pan (r.slide z m)) := by
  have h : Permitted q ⊤ (r.slide z m) := by
    rw [Permitted, slide, Stencil.all_map]
    exact Stencil.All.mono hm (fun _ _ h => ⟨h.1.right _, trivial⟩)
  have k := h.kin r r
  rwa [flip_self] at k

variable {r} [r.Stamped]

theorem Shift.dist {x' y' : r.Pan X} (h : r.Shift z x y) (k : r.Shift z x' y')
    (hx : r.Fits p x) (hy : r.Fits (p.right z) y)
    (hx' : r.Fits p x') (hy' : r.Fits (p.right z) y') :
    dist y y' = dist x x' := by
  have hw : p.mass ≤ (⟨p.mass,p.mass_nonneg⟩ : NNReal) := le_rfl
  rw [← r.dist_stamp hw hx hx']
  erw [← r.dist_stamp ((p.mass_right z).le.trans hw) hy hy', ← h _, ← k _, (T.actAt r.x z).dist_app]

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [r.M.R.IsDense] [r.M.R.FormComplete]

theorem Shift.here (h : r.Shift z x y) (hx : r.Fits p x) (hy : r.Fits (p.right z) y)
    (hp : Native q p) (hk : r.Local q x) :
    r.Local q y := by
  have paired : r.Paired r q ⊤ p x x := ⟨hk,hp,hx.le, by rw [turn_self]; exact hx.le⟩
  obtain ⟨a,ha,hs,l,-⟩ := paired.approx
  have m : Tendsto (fun n => r.pan (r.slide z (a n))) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero] at l ⊢
    refine l.congr' (Eventually.of_forall fun n => ?_)
    have k := (hs n).fits
    exact (Shift.dist (fun w => r.act_stamp_pan w z (a n)) h k (r.fits_pan_slide z k)
      hx hy).symm
  exact Kin.limit m m (fun n => r.slide_local z (ha n))

variable [LevelSourceAPI] [T.ProductLaws]

omit [LevelSourceAPI] in
theorem Shift.load (h : r.Shift z x y) (hx : r.Woven x) (hy : r.Woven y) (w : NNReal) :
    T.D.action.act z (r.load w x) = r.load w y := by
  apply (T.axis r.x).injective
  rw [← T.actAt_axis, r.axis_load _ hx, r.axis_load _ hy, h w]

omit [r.M.R.FormComplete] in
theorem Shift.colen_mask (h : r.Shift z x y) (hx : r.Fits p x) (hy : r.Fits (p.right z) y)
    {m : Profile T.K} (hm : m ≤ p) :
    (y ⊔ r.slot (m.right z) X).colen = (x ⊔ r.slot m X).colen := by
  have hw : p.mass ≤ (⟨p.mass,p.mass_nonneg⟩ : NNReal) := le_rfl
  have k := (p.mass_right z).le.trans hw
  have l := (r.fits_slot _ X).mono hm
  have u := (r.fits_slot (m.right z) X).mono (show _ ≤ p.right z from fun a => hm _)
  have a := r.stamped.rank hw (hx.sup l.woven)
  have b := r.stamped.rank k (hy.sup u.woven)
  erw [r.stamp_sup hw hx l, stamp_slot, den] at a
  erw [r.stamp_sup k hy u, stamp_slot, den, ← h,
    ← A.actAt_kernel, ← (T.actAt r.x z).app_cyl, ← RawPP.Hom.app_sup,
    (T.actAt r.x z).rk_app,a] at b
  exact (sub_right_inj.mp b).symm

variable (c : Backdrop T) [LengthComplete B.R.G] [r.DL]

theorem Shift.occ (L : (c.seat A).ReadLaw) (h : r.Shift z x y) {p : Profile c.sky.G}
    (hx : r.Fits (inflate c.q p) x)
    (hy : r.Fits ((inflate c.q p).right z) y) :
    (r.occ c (p.right (TimeGroup.map c.q.proj z)) y).toFun =ᵐ[c.sky.κ]
      (r.occ c p x).right (TimeGroup.map c.q.proj z) := by
  let u := TimeGroup.map c.q.proj z
  apply Seat.ae_eq_of_masks
  intro s hs
  have hv : MeasurableSet ((· * u) ⁻¹' s) :=
    hs.preimage (measurable_id.mul_const u)
  have e (f : Profile c.sky.G) :
      (f.right u).restrict hs = (f.restrict hv).right u := by
    ext a
    by_cases ha : a ∈ s <;> simp [Set.indicator,ha]
  have k := hy
  rw [← inflate_right] at k
  rw [r.occ_mask c L k, e, e, Profile.mass_right, r.occ_mask c L hx, letter,
    inflate_right]
  exact h.colen_mask hx hy ((inflate_le c.q).mpr
    (le_sup_left.trans (restrict_sup_compl p hv).le))

theorem gloss_of_marginal (law : (c.seat A).ApertureLaw)
    (L : (c.seat A).ReadLaw)
    (m : ∀ {X p} {x : r.Pan X}, r.Local c.q x → r.Fits (inflate c.q p) x →
      (c.seat A).Marginal (B.R.ofN X) p (r.quill c x)) :
    r.Gloss c where
  law := law
  display {X} p {w} _ {x} hk le := by
    have hx : r.Fits (inflate c.q p) x := ⟨hk.woven,le⟩
    refine ⟨r.occ c p x,r.mass_occ c L hx,r.moment_occ c L hx,
      r.load w x,r.axis_load _ hx.woven, ?_⟩
    intro z
    obtain ⟨y,hy,h⟩ := r.exists_shift z hx
    change r.Shift z x y at h
    have local_y := h.here hx hy (native _ _) hk
    rw [h.load hx.woven hy.woven]
    refine ⟨r.quill c y, r.quill_nonneg c y w, m local_y ?_, h.occ c L hx hy⟩
    rwa [π, inflate_right]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
