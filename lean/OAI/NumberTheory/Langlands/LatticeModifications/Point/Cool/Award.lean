module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool.Fund
public import OAI.NumberTheory.Langlands.LatticeModifications.Tide
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleck.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool.Blank

/-! # Awarding point vouchers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
open Filter Rates _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {I : Type} {o : Beacon B I} {l : S.Scope o.p}
  {U : UFrame I} {y : ℕ → S.QuakeShape}
  {r : Station I l y} {A : Badges}

  {k : ℕ} {h : Neutral l.perm ((y k).profile false).word}
open Drift FieldSetup

omit [GenericKit] [VelocityKit] in
lemma flux (b : Blot S) {x : ℝ} (hx : 0 < x) :
    simplexVol (S.clock.spreadAxes b.w) x = b.flux x := by
  have q : (∏ j, S.clock.spreadAxes b.w j) = b.jac := by
    change ∏ j : S.clock.Osc, b.w j.1 = ∏ i, _
    rw [Fintype.prod_sigma]
    simp
  simp only [simplexVol, ite_eq_right hx.not_ge, ClockData.card_osc, q, Blot.flux]

variable [Serre.Available.{0}]
  {T : Tray l ((y k).one false h)} {f : Fleck r.v k}
  {z : k ∈ A.slots} {hc : (page r A).Valid U} {v : Viewport U}
  {d' J : ℝ}

lemma subsidize (rk : ∀ i, (o.out i).vox.RankLaw)
    (roof : (job A f).Roof hc v)
    {y₀ : ((y k).one false h).Coast}
    (acc : f.Focus U (radio y₀) d')
    {m : I → Micro}
    (fund : Fund U z (blank r A m) (f.solo y₀) f.blot.w J)
    {d x} (hd : 0 < d) (hx : 0 < x) (hj : x < J) :
    (job A f).Paid hc v d x := by

  have : Unique (f.solo y₀).ι := inferInstanceAs (Unique Unit)
  have reg : Register U (f.solo y₀) f.blot.w d' (fun _ => f) :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => acc⟩
  apply roof.paid_by hd hx
  intro a b c ha hab hbc hc'
  have pos := ha.trans (hab.trans hbc)
  have vc : Voucher z (blank r A m) (f.solo y₀) () f f.blot.w v d' d c (fun _ => 0) := by
    refine ⟨1,one_pos,.of_forall fun i P _ _ => ?_⟩
    exact blank_paint (loss := fun _ => 0) (m := m) (z := (⟨k,z⟩ : A.slots)) (r := r)
      rk P (mul_pos (v.width_pos i) hd) pos
  have e := fund reg (fun _ => roof) hd ha hab hbc (hc'.trans_lt hj) (fun _ => ha.le) vc
  rw [vault_one, Fintype.sum_unique, flux f.blot ha,
    simplexVol,ite_eq_left le_rfl,sub_zero] at e
  refine le_trans (le_of_eq ?_) (e.trans ((page r A).sound v |>.clip_printPic_le ..))
  change _ * (r.s0.sigma A * f.blot.rent a) =
    (c-b)*d*(f.blot.area * f.blot.flux a)*_
  rw [f.blot.rent_eq]
  ring

def Mobile (r : Station I l y) (A : Badges) (U : UFrame I) : Prop :=
  ∀ᶠ i in U.f, ∀ (x : r.poses A i) (w : l.Window), w.1 = 1 →
    (page r A).cut i (x.reframe w) = (page r A).cut i x

section
variable {w : S.clock.Panel → ℝ} {fs : T.ι → Fleck r.v k}
local notation "L" => fun j => job A (fs j)

lemma snow_cover [U.CI] (z : k ∈ A.slots)
    (reg : Register U T w d' fs) (roof : ∀ j, (job A (fs j)).Roof hc v)
    (move : Mobile r A U) (width : ∀ i, v.width i = 1)
    {d} (hd : 0 < d) (le : ∀ j, d * ((y k).arr false).boxSpeed o.p w j ≤ d')
    (K : ℝ) :
    (page r A).Supplied hc v (Tray.snow r ⟨k,z⟩ (h := h) T w d) (K*d)
      (vault (L) hc v d K) := by
  apply (vault_covers roof hd K).relabel
  filter_upwards [reg.thaw le,move] with i t mv x hx
  obtain ⟨j,g,hg,p⟩ := t _ hx.2
  refine ⟨x.reframe g, Set.mem_iUnion₂.mpr ⟨j,Set.mem_univ _,⟨z,?_⟩,hx.1⟩, mv _ _ hg⟩
  change (x.pair ⟨k,z⟩).window g ∈ (fs j).zone i (v.width i * d)
  rwa [width,one_mul]

end
omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma rate_floor {p : Nat.Primes} {l : S.Scope p} {Y : Wall.Shape (l.roster Unit)}
    (T : Tray l Y) (b : Blot S) (hw : ∀ i, 0 < b.w i) {m : T.ι}
    (area : b.area = (T.foot m).area)
    {σ} (pos : 0 < σ) {t K c loss} (ht : 0 ≤ t) (lt : t < c)
    (gap : σ*T.size*(b.flux K-b.flux c) + σ*b.rent t < loss) :
    ∃ a ∈ Set.Ioo t c, σ*T.size*b.flux K-loss ≤
      (∑ j, (T.foot j).area*
        (simplexVol (S.clock.spreadAxes b.w) a -
         simplexVol (S.clock.spreadAxes b.w) (T.skip m t j))) * σ := by
  have lim := (((b.flux_continuous.tendsto c).mono_left
    (show 𝓝[<] c ≤ _ from nhdsWithin_le_nhds)).const_mul T.size |>.sub_const (b.rent t)).mul_const σ
  have low : σ*T.size*b.flux K-loss < (T.size*b.flux c-b.rent t)*σ := by linarith only [gap]
  obtain ⟨a,en,ia⟩ := ((lim.eventually (le_mem_nhds low)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT lt))).exists

  refine ⟨a,ia, le_trans en (mul_le_mul_of_nonneg_right ?_ pos.le)⟩
  simp_rw [flux b (ht.trans_lt ia.1),mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Tray.size]
  apply sub_le_sub_left
  rw [Finset.sum_eq_single m]
  · rw [← area,Tray.skip,ite_eq_left rfl,b.rent_eq]
    apply mul_le_mul_of_nonneg_left _ b.area_nonneg
    rcases ht.eq_or_lt with rfl|ht
    · simpa [simplexVol] using b.flux_nonneg hw (le_refl 0)
    exact (flux _ ht).le
  · intro j _ ne; simp [Tray.skip,ne,simplexVol]
  · simp

lemma award [U.CI]
    {fs : T.ι → Fleck r.v k}
    (reg : Register U T f.blot.w d' fs)
    {m} (mark : fs m = f) (roof : ∀ j, (job A (fs j)).Roof hc v)
    (nw : S.clock.Native o.p ((y k).order false) f.blot.w)
    (move : Mobile r A U) (width : ∀ i, v.width i = 1)
    {g : Shift r A}
    (fund : Fund U z g T f.blot.w J)
    {d K b t loss} (hd : 0 < d)
    (le : ∀ j, d * ((y k).arr false).boxSpeed o.p f.blot.w j ≤ d')
    (hj : K < J) (hb : 0 ≤ b) (ht : 0 ≤ t) (lt : t < K-b/d)
    (gap : r.s0.sigma A*T.size*(f.blot.flux K-f.blot.flux (K-b/d)) + (job A f).r t < loss)
    (vc : ∃ᶠ u in 𝓝[>] (0:ℝ), Voucher z g T m f f.blot.w v d' u (K-b/d) (T.skip m t))
    {x} (retain : ∀ y, (page r A).Supplied hc v
        (Tray.snow r ⟨k,z⟩ (h := h) T f.blot.w d) (K*d) y → x ≤ y) :
    Roast.Refund (g.optic v) x b (r.s0.sigma A*T.size*f.blot.flux K) loss := by

  have low := sub_le_self K (div_nonneg hb hd.le)
  have pos := (ht.trans_lt lt).trans_le low
  apply refund roof _ hd hb pos _ _ (retain _ (snow_cover z reg roof move width hd le K))
  · simp only [job, Station.lease, Blot.rent_eq, ← Finset.mul_sum]
    rw [mul_assoc]
    unfold Blot.flux Blot.jac
    simp_rw [reg.area,reg.weight]
    rw [← Finset.sum_mul, ← Tray.size]
  · obtain ⟨a,ia,ha⟩ := rate_floor T f.blot nw.pos (mark ▸ reg.area m)
      (r.s0.sigma_pos A) ht lt gap
    obtain ⟨x,hax,hx⟩ := exists_between ia.2
    refine (vc.and_eventually (eventually_mem_set.mpr self_mem_nhdsWithin)).mono ?_
    rintro u ⟨p,hu : 0 < u⟩
    have del := mul_pos (sub_pos.mpr hx) hu
    refine ⟨_,del,le_trans (mul_le_mul_of_nonneg_left ha del.le) ?_⟩
    rw [← mul_assoc]
    apply fund reg roof hu (ht.trans_lt ia.1) hax hx (low.trans_lt hj) _
      (m := m) (by rw [mark]; exact p)
    intro j
    rw [Tray.skip]; split
    · exact ia.1.le
    exact ht.trans ia.1.le
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
