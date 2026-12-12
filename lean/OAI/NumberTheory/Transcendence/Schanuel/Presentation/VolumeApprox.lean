module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LiteralProduct
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice

/-!
# Volume-accurate pairs

The tensor-product volume Law; and its application to arrows.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation


/-- A frame has bounded dimension at the scale. -/
def DimFits {ι : Type} (W : Env ι) (d : Bulk ι) (X : Frame ι) : Prop :=
  ∃ x, Tendsto (fun i => X.dim i / d i) W.U (𝓝 x)

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

lemma DimFits.reg (W : Env ι) (R : Reg ι) : DimFits W R.bulk R :=
  W.fits_refl R.bulk

namespace Rep

def density (p : Rep W d X) (i : ι) : ℝ :=
  (p.pp i).total (W.bell i) / d i

/-- The intensive volume with an extra factor: relative dimension
of a different frame at its scale. -/
def cross (p : Rep W d X) (e : Bulk ι) (Y : Frame ι) : RealGerm W.U :=
  trim W.U (fun i => (Y.dim i / e i) * p.density i)

lemma cross_reg (p : Rep W d X) (R : Reg ι) : p.cross R.bulk R = p.vol := by
  simp [cross, div_self (R.dim_pos _).ne']
  rfl

/-- A pair whose tensor-product volume equals the expected one. -/
def Accurate (p : Rep W d X) (q : Rep W e Y) : Prop :=
  (p.prod q).vol = p.cross e Y + q.cross d X

lemma cross_congr {p p' : Rep W d X} (hy : DimFits W e Y) (h : p.vol = p'.vol) :
    p.cross e Y = p'.cross e Y := by
  obtain ⟨a,ha⟩ := hy
  have h : trim W.U p.density = trim W.U p'.density := h
  rw [trim_eq_iff] at h
  rw [cross, cross, trim_eq_iff]
  simpa only [mul_sub, mul_zero] using ha.mul h

lemma cross_defect [Sound] (p : Rep W d X) (r : Rep W d Z)
    (hy : DimFits W e Y) (M : Mats Z X) :
    (p.merge r M).cross e Y + (p.guardAlong r M).cross e Y =
      p.cross e Y + r.cross e Y := by
  obtain ⟨a,ha⟩ := hy
  have h : trim W.U (p.merge r M).density + trim W.U (p.guardAlong r M).density =
      trim W.U p.density + trim W.U r.density :=
    Sound.valid.defect ..
  rw [← trim_add, ← trim_add, trim_eq_iff] at h
  unfold cross
  rw [← trim_add, ← trim_add, trim_eq_iff]
  simpa only [mul_sub, mul_add, mul_zero] using ha.mul h

lemma defect_vol (p : Rep W d X) (q : Rep W e Y) :
    trim W.U (fun i => TensorBound.defect (W.bell i) (p.pp i) (q.pp i) / (d i * e i)) =
    (p.prod q).vol - (p.cross e Y + q.cross d X) := by
  rw [vol, cross, cross, ← trim_add, ← trim_sub]
  apply congrArg (trim _)
  ext i
  simp only [prod_pp, Bulk.mul_apply, density, TensorBound.defect]
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (e i), sub_div, sub_div,
    sub_add_eq_sub_sub]
  rfl

private lemma trim_nonpos_aux {p d' e' k : ι → ℝ} {C : ℝ}
    (hd : W.Mild (fun i => d' i / d i))
    (he : W.Mild (fun i => e' i / e i))
    (hk : W.Mild (fun i => k i / W.eps i)) (hc : 0 ≤ C)
    (h : ∀ᶠ i in W.U, 0 ≤ d' i ∧ 0 ≤ e' i ∧
      p i ≤ C * k i * d' i * e' i / (d i * e i)) :
    trim W.U p ≤ 0 := by
  have hd₁ := hd.max (W.mild_const 0)
  have he₁ := he.max (W.mild_const 0)
  have hk₁ := hk.const_mul hc
  have t := (((hk₁.mul hd₁ (fun _ => le_max_right ..)).mul he₁
    (fun _ => le_max_right ..)).max (W.mild_const 0)).tendsto (fun _ => le_max_right ..)
  rw [← trim_zero t]
  apply trim_mono
  filter_upwards [h] with i hi
  rw [max_eq_left (div_nonneg hi.1 (d.pos i).le), max_eq_left (div_nonneg hi.2.1 (e.pos i).le)]
  refine hi.2.2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left ..) (W.eps_pos i).le)
  apply le_of_eq
  rw [← mul_assoc, ← mul_assoc, mul_left_comm (W.eps i) C,
    mul_div_cancel₀ _ (W.eps_pos i).ne']
  ring

private lemma pair_mild (p : Rep W d X) (q : Rep W e Y) :
    W.Mild (fun i => ((W.bell i).t + (p.pp i).portLayout.rad + (q.pp i).portLayout.rad) / W.eps i) := by
  simp only [add_div]
  exact Pace.Mild.add (Pace.Mild.add ((W.mild_const 1).of_le
    (fun i => (div_le_one (W.eps_pos i)).mpr (W.t_le i))) p.rad) q.rad

variable [HasInterchange]

lemma le_vol_prod (p : Rep W d X) (q : Rep W e Y) :
    p.cross e Y + q.cross d X ≤ (p.prod q).vol := by
  rw [← sub_nonneg, ← defect_vol, ← neg_nonpos, ← trim_neg]
  obtain ⟨C,h⟩ := HasInterchange.bounds
  refine trim_nonpos_aux p.size q.size (pair_mild p q) h.nonneg (.of_forall fun i =>
    ⟨(p.pp i).size_nonneg, (q.pp i).size_nonneg, ?_⟩)
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (h.lower ..) (mul_pos (d.pos i) (e.pos i)).le

lemma accurate_small (p : Rep W d X) (q : Rep W e Y)
    {a b m n : ι → ℝ}
    (ha : W.Mild (fun i => a i / W.eps i)) (hm : W.Mild (fun i => m i / d i))
    (hp : ∀ᶠ i in W.U, (p.pp i).gen.Small (a i) (m i))
    (hb : W.Mild (fun i => b i / W.eps i)) (hn : W.Mild (fun i => n i / e i))
    (hq : ∀ᶠ i in W.U, (q.pp i).gen.Small (b i) (n i)) : p.Accurate q := by

  refine le_antisymm ?_ (le_vol_prod p q)
  rw [← sub_nonpos, ← defect_vol]
  obtain ⟨C,h⟩ := HasInterchange.bounds
  have hk := ((pair_mild p q).add ha).add hb
  simp only [← add_div] at hk
  refine trim_nonpos_aux hm hn hk h.nonneg ?_
  filter_upwards [hp,hq] with i s t
  exact ⟨s.size_nonneg,t.size_nonneg,div_le_div_of_nonneg_right
    (h.upper _ _ _ s t) (mul_pos (d.pos i) (e.pos i)).le⟩

lemma accurate_gen_left (g : ∀ i, Gen (X i)) {hs hr} (q : Rep W e Y) :
    (ofGen (d := d) X g hs hr).Accurate q := by
  unfold Accurate
  rw [← sub_eq_zero, ← defect_vol]
  simp [HasInterchange.exact_left]

lemma accurate_gen_right (p : Rep W d X) (g : ∀ i, Gen (Y i)) {hs hr} :
    p.Accurate (ofGen (d := e) Y g hs hr) := by
  unfold Accurate
  rw [← sub_eq_zero, ← defect_vol]
  simp [HasInterchange.exact_right]

variable [Sound]

lemma prod_lat_arrow_left {p : Rep W d X} {q : Rep W e Y} {r : Rep W d Z}
    {M : Mats Z X} (ha : p.Accurate q) (hy : DimFits W e Y)
    (h : p.lat.Arrow r.lat M) :
    (p.prod q).lat.Arrow (r.prod q).lat (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  obtain ⟨t,h₁,h₂,hv⟩ := (lat_arrow.mp h).shrink
  refine lat_arrow.mpr (Arrow.of_shrink ?_ (h₂.prod_left q) ?_)
  · simpa using! h₁.prod_left q
  · exact ha.trans_le ((congrArg (· + _) (cross_congr hy hv).symm).trans_le
      (le_vol_prod ..))

/-- Arrows out of a pair with expected volume tensor to arrows. -/
lemma prod_lat_arrow {p : Rep W d X} {q : Rep W e Y} {r : Rep W d Z} {s : Rep W e T}
    {M : Mats Z X} {N : Mats T Y} (ha : p.Accurate q)
    (hx : DimFits W d X) (hy : DimFits W e Y)
    (h : p.lat.Arrow r.lat M) (k : q.lat.Arrow s.lat N) :
    (p.prod q).lat.Arrow (r.prod s).lat (fun i => M i ⊗ₖ N i) := by
  obtain ⟨t,h₁,h₂,hv⟩ := (lat_arrow.mp h).shrink
  obtain ⟨u,k₁,k₂,kv⟩ := (lat_arrow.mp k).shrink
  refine lat_arrow.mpr (Arrow.of_shrink ?_ (h₂.prod k₂) ?_)
  · simpa using! h₁.prod k₁
  · rw [ha, ← cross_congr hy hv, ← cross_congr hx kv]
    exact le_vol_prod ..

lemma prod_lat_congr {p r : Rep W d X} {q s : Rep W e Y}
    (a : p.Accurate q) (b : r.Accurate s) (hx : DimFits W d X) (hy : DimFits W e Y)
    (h : p.lat = r.lat) (k : q.lat = s.lat) :
    (p.prod q).lat = (r.prod s).lat := by
  apply le_antisymm
  · have h₁ : p.lat.Arrow r.lat 1 := h.le
    have k₁ : q.lat.Arrow s.lat 1 := k.le
    simpa using! prod_lat_arrow a hx hy h₁ k₁
  · have h₁ : r.lat.Arrow p.lat 1 := h.ge
    have k₁ : s.lat.Arrow q.lat 1 := k.ge
    simpa using! prod_lat_arrow b hx hy h₁ k₁

lemma prod_lat_congr_left {p r : Rep W d X} {q : Rep W e Y}
    (a : p.Accurate q) (b : r.Accurate q) (hy : DimFits W e Y)
    (h : p.lat = r.lat) :
    (p.prod q).lat = (r.prod q).lat := by
  apply le_antisymm
  · have h₁ : p.lat.Arrow r.lat 1 := h.le
    simpa using! prod_lat_arrow_left a hy h₁
  · have h₁ : r.lat.Arrow p.lat 1 := h.ge
    simpa using! prod_lat_arrow_left b hy h₁
