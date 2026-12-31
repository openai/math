module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.LossRad
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampAction

/-!
# Closure of pairs with negligible leakage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r s : Reed A) {X : B.R.N}

open Arith.Bundle.Panel
open Filter Topology

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [r.Stamped] [r.M.R.IsDense] [r.M.R.FormComplete]
  [T.ProductLaws] [s.DL]
  {q : LieQuotient T.K} {G : (duo T).Sub} {p : Profile T.K} {w : NNReal}
  {x u : r.Pan X} {y v : s.Pan X}

theorem source_sup (hx : r.Fits p x) (hu : r.Fits p u) (hw : p.mass ≤ w)
    (f D : Profile T.K) :
    r.sourcePan s w f D (x ⊔ u) = r.sourcePan s w f D x ⊔ r.sourcePan s w f D u := by
  unfold sourcePan
  rw [r.stamp_sup hw hx hu, s.red_sup D (r.stamp_const w hx.woven) (r.stamp_const w hu.woven)]
  symm
  exact (sup_sup_sup_comm _ _ _ _).trans (by simp)

variable {r s} [s.M.R.IsDense] [s.M.R.FormComplete]

theorem loss_sup_inf (h : r.Paired s q G p x y) (k : r.Paired s q G p u v)
    (hw : p.mass ≤ w) (f : Profile T.K) :
    r.loss s w f (x ⊔ u) (y ⊔ v) + r.loss s w f (x ⊓ u) (y ⊓ v) ≤
      r.loss s w f x y + r.loss s w f u v := by
  have hy := h.symm.fits.bound
  have hv := k.symm.fits.bound
  let D := r.turn s p
  have hi : r.sourcePan s w f D (x ⊓ u) ≤
      r.sourcePan s w f D x ⊓ r.sourcePan s w f D u := by
    rw [sourcePan, r.stamped.inf w h.kin.woven k.kin.woven]
    exact le_inf (sup_le_sup_right (s.mono_red D inf_le_left) _)
      (sup_le_sup_right (s.mono_red D inf_le_right) _)
  rw [r.loss_pan s w f _ (h.sup k.kin).right, r.loss_pan s w f _ (h.inf k).right,
    r.loss_pan s w f x h.right, r.loss_pan s w f u k.right, r.source_sup s h.fits k.fits hw]
  unfold targetPan
  rw [s.M.cagePan_sup hy hv, s.M.cagePan_inf hy hv]
  exact (add_le_add le_rfl (gap_mono_left hi _)).trans (gap_sup_add_gap_inf ..)

variable [A.Unit] [LevelSourceAPI] [s.e.Valid]

theorem clean_sup_inf (h : r.Paired s q G p x y) (k : r.Paired s q G p u v)
    (hx : r.Clean s x y) (hu : r.Clean s u v) :
    r.Clean s (x ⊔ u) (y ⊔ v) ∧ r.Clean s (x ⊓ u) (y ⊓ v) := by
  have hs := h.sup k.kin
  have hi := h.inf k
  have lim (w : NNReal) (hw : p.mass < w) :
      Tendsto (fun f => (r.loss s w f x y + r.loss s w f u v) / f.mass) (drain A) (𝓝 0) := by
    have pos := p.mass_nonneg.trans_lt hw
    simpa only [add_div, add_zero] using Tendsto.add (hx w pos) (hu w pos)
  constructor
  · refine clean_of_broad hs.kin.woven hs.right p.mass fun w hw =>
      dry_of_le hs.symm.fits.bound (lim w hw) (Eventually.of_forall fun f =>
        div_le_div_of_nonneg_right ?_ f.mass_nonneg)
    exact (le_add_of_nonneg_right (r.loss_nonneg s w f _ hi.symm.fits.bound)).trans
      (loss_sup_inf h k hw.le f)
  · refine clean_of_broad hi.kin.woven hi.right p.mass fun w hw =>
      dry_of_le hi.symm.fits.bound (lim w hw) (Eventually.of_forall fun f =>
        div_le_div_of_nonneg_right ?_ f.mass_nonneg)
    exact (le_add_of_nonneg_left (r.loss_nonneg s w f _ hs.symm.fits.bound)).trans
      (loss_sup_inf h k hw.le f)

variable [r.Score s]

omit [s.e.Valid] in
theorem loss_lt_of_close (h : r.Paired s q G p x y) (k : r.Paired s q G p u v)
    (hw : p.mass < w) (hu : r.Dry s w u v) {ε : ℝ}
    (he : r.balance s u - r.balance s (x ⊔ u) + gap v y < ε) :
    ∀ᶠ f in drain A, r.loss s w f x y / f.mass < ε := by
  let d := r.balance s u - r.balance s (x ⊔ u)
  have bd := (((r.wt_div s).mul_const d).add hu).add_const (gap v y)
  rw [add_zero, one_mul] at bd
  have col := h.sup k.kin
  filter_upwards [bd.eventually (gt_mem_nhds he), pos A, small A (p.mass_nonneg.trans_lt hw),
    Score.eq (s := s) h.native hw k.kin.here k.left,
    Score.eq (s := s) h.native hw col.kin.here col.left] with f hf hp ht hj hc
  change _ + _ + gap v y < ε at hf
  refine lt_of_le_of_lt ?_ hf
  obtain ⟨D,hD,hj,hc⟩ := ((eventually_ge_atTop (r.turn s p)).and (hj.and hc)).exists
  have SD := s.L.slot_anti (s.M.bundle X) hD
  have fst : gap (r.sourcePan s w f D x) (r.sourcePan s w f D u) = r.wt s f * d := by
    rw [gap_colen, ← r.source_sup s h.fits k.fits hw.le, hj, hc, ← mul_sub]
  have snd : gap (r.targetPan s w f v) (r.targetPan s w f y) = f.mass * gap v y := by
    rw [targetPan,targetPan,s.M.gap_cagePan k.symm.fits.bound h.symm.fits.bound,r.cork_gauze ht]
  calc
    _ ≤ (r.wt s f * d + r.loss s w f u v + f.mass * gap v y) / f.mass := by
      rw [r.loss_pan s w f _ (SD.trans h.right), r.loss_pan s w f _ (SD.trans k.right),
        ← fst, ← snd]
      exact div_le_div_of_nonneg_right ((gap_triangle _ (r.targetPan s w f v) _).trans
        (add_le_add (gap_triangle ..) le_rfl)) hp.le
    _ = _ := by field_simp

theorem clean_limit {a : ℕ → r.Pan X} {b : ℕ → s.Pan X}
    (h : r.Paired s q G p x y) (k : ∀ n, r.Paired s q G p (a n) (b n))
    (la : Tendsto a atTop (𝓝 x)) (lb : Tendsto b atTop (𝓝 y))
    (c : ∀ n, r.Clean s (a n) (b n)) : r.Clean s x y := by
  refine clean_of_broad h.kin.woven h.right p.mass fun w hw =>
    dry_of_lt h.symm.fits.bound fun ε he => ?_
  have B := r.continuousOn_balance s p x h.left
  have l₁ := B.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨la, Eventually.of_forall
    (fun n => (k n).left)⟩)
  have lc : Tendsto (fun n => x ⊔ a n) atTop (𝓝 x) := by
    simpa only [sup_idem] using (tendsto_const_nhds (x := x)).sup_nhds la
  have l₂ := B.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lc, Eventually.of_forall
    (fun n => h.left.trans le_sup_left)⟩)
  have lg : Tendsto (fun n => gap (b n) y) atTop (𝓝 (gap y y)) :=
    (continuous_gap.tendsto (y,y)).comp (lb.prodMk_nhds tendsto_const_nhds)
  have l := (l₁.sub l₂).add lg
  rw [sub_self, gap_self, add_zero] at l
  obtain ⟨n,hn⟩ := (l.eventually (gt_mem_nhds he)).exists
  exact loss_lt_of_close h (k n) hw (c n w (p.mass_nonneg.trans_lt hw)) hn

omit [s.e.Valid] [s.DL] [T.ProductLaws] [r.Stamped] in
theorem parity_of_leak [(drain A).NeBot] [r.Leak s] [r.DL] : r.Parity s := by
  apply parity_of_le
  intro X q p x y h
  obtain ⟨w, hw⟩ : ∃ w : NNReal, p.mass < w :=
    ⟨⟨p.mass+1, add_nonneg p.mass_nonneg zero_le_one⟩, lt_add_one _⟩
  have hp := p.mass_nonneg.trans_lt hw
  have l := ((r.wt_div s).mul_const (r.balance s x)).add (Leak.dry h w hp)
  rw [one_mul, add_zero] at l
  apply ge_of_tendsto l
  filter_upwards [pos A, small A hp, Score.eq (s := s) h.native hw h.kin.here h.left]
    with f hf ht hj
  obtain ⟨D,hD,hj⟩ := ((eventually_ge_atTop (r.turn s p)).and hj).exists
  have hc : (r.targetPan s w f y).colen = f.mass * y.colen := by
    rw [targetPan, s.M.colen_cagePan h.symm.fits.bound,r.cork_gauze ht]
  have le := (s.L.slot_anti _ hD).trans h.right
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hf, mul_comm, ← hj, ← hc,
    r.loss_pan s w f x le, colen_eq, colen_eq]
  exact gap_triangle ..

theorem leak_of_red
    (red : ∀ {X q p}, Native q p → ∀ d : (duo T).pred X,
      r.Clean s (r.red p d) (s.red (r.turn s p) d)) :
    r.Leak s where
  dry {X q G p x y} h := by
    suffices ∀ m : Motif T X, Permitted q G m →
        r.Clean s (r.pan m) (s.pan (r.flip s m)) by
      obtain ⟨a,c,k,la,lb⟩ := h.approx
      exact clean_limit h k la lb (fun n => this _ (c n))
    intro m hm
    induction m with
    | red p d => exact red hm.1 d
    | join i j ih jh =>
      have ki : Permitted q G i := hm.1
      have kj : Permitted q G j := hm.2
      exact (clean_sup_inf ((ki.paired r s).widen hm.extent le_sup_left)
        ((kj.paired r s).widen hm.extent le_sup_right) (ih ki) (jh kj)).1
    | meet i j ih jh =>
      have ki : Permitted q G i := hm.1
      have kj : Permitted q G j := hm.2
      exact (clean_sup_inf ((ki.paired r s).widen hm.extent le_sup_left)
        ((kj.paired r s).widen hm.extent le_sup_right) (ih ki) (jh kj)).2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
