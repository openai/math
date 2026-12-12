module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceCharts

/-!
# A planar fan

Glue m quadrants cyclically; map to the plane by the L¹ radius
and a piecewise-linear angle parameter. Decode linearly in a finite
collection of cones; describe all collisions of the encoding.

Also some `Lines` API for finite unions of exceptional rays.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal

namespace Lines

variable {s t : Set ℂ}

lemma empty : Lines ∅ := ⟨∅, nofun⟩

lemma mono (h : Lines s) (sub : t ⊆ s) : Lines t :=
  let ⟨D,g⟩ := h
  ⟨D,fun z hz => g z (sub hz)⟩

lemma union (hs : Lines s) (ht : Lines t) : Lines (s ∪ t) := by
  classical
  obtain ⟨D,f⟩ := hs
  obtain ⟨E,g⟩ := ht
  refine ⟨D ∪ E, ?_⟩
  rintro z (hz|hz)
  · obtain ⟨d,hd,h⟩ := f z hz
    exact ⟨d,Finset.mem_union_left _ hd,h⟩
  · obtain ⟨d,hd,h⟩ := g z hz
    exact ⟨d,Finset.mem_union_right _ hd,h⟩

lemma iUnion {I : Type*} [Finite I] {s : I → Set ℂ} (h : ∀ i, Lines (s i)) : Lines (⋃ i, s i) := by
  classical
  let := Fintype.ofFinite I
  choose D g using h
  refine ⟨Finset.univ.biUnion D, fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨d,hd,e⟩ := g i z hi
  exact ⟨d,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hd⟩,e⟩

lemma ray (y : ℂ) {s : Set ℂ} (h : ∀ z ∈ s, ∃ t : ℝ, z = t • y) : Lines s :=
  ⟨{(0,y)},fun z hz => ⟨_,Finset.mem_singleton_self _,by simpa using h z hz⟩⟩

lemma re : Lines {z | z.re = 0} :=
  ray Complex.I fun z (hz : z.re = 0) => ⟨z.im, by apply Complex.ext <;> simp [hz]⟩

lemma im : Lines {z | z.im = 0} :=
  ray 1 fun z (hz : z.im = 0) => ⟨z.re, by apply Complex.ext <;> simp [hz]⟩

lemma preimage (hs : Lines s) (b : ℂ) {f : ℂ →L[ℝ] ℂ} (hf : f.det ≠ 0) :
    Lines ((fun z => b + f z) ⁻¹' s) := by
  classical
  let e := f.toLinearMap.equivOfDetNeZero hf
  obtain ⟨D,g⟩ := hs
  refine ⟨D.image fun d => (e.symm (d.1-b), e.symm d.2), fun z hz => ?_⟩
  obtain ⟨d,hd,t,h⟩ := g (b + f z) hz
  refine ⟨_,Finset.mem_image_of_mem _ hd,t,?_⟩
  apply e.injective
  rw [map_add,map_smul,e.apply_symm_apply,e.apply_symm_apply]
  change f z = _
  rw [sub_add_eq_add_sub,h.symm]
  abel

end Lines

/-- By the real basis (cf. Mathlib `det_rotation` and
Arcs.Surface.Hodge.Energy `Plane.det`). -/
lemma det_two (f : ℂ →L[ℝ] ℂ) :
    f.det = (f 1).re * (f Complex.I).im - (f Complex.I).re * (f 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

namespace Fan

def radius (z : ℂ) : ℝ := |z.re| + |z.im|

lemma cont_radius : Continuous radius := by unfold radius; fun_prop

lemma norm_le_radius (z : ℂ) : ‖z‖ ≤ radius z := Complex.norm_le_abs_re_add_abs_im z

lemma radius_le (z w : ℂ) : radius w ≤ radius z + 2 * dist z w := by
  have hr := Complex.abs_re_le_norm (z-w)
  rw [Complex.sub_re] at hr
  have hi := Complex.abs_im_le_norm (z-w)
  rw [Complex.sub_im] at hi
  unfold radius
  rw [dist_eq_norm]
  have aux (a b : ℝ) : |b| ≤ |a| + |a-b| := by simpa using abs_sub_le 0 a b
  linarith [aux z.im w.im, aux z.re w.re]

/-- L¹ radius `t`, angular parameter `u` in `[0,4t]`; walk
counterclockwise around the diamond starting on the right. -/
def walk (t u : ℝ) : ℂ :=
  ⟨|u - 2*t| - t, max (min u (2*t-u)) (u - 4*t)⟩

lemma radius_walk {t u : ℝ} (hu : u ∈ Icc 0 (4*t)) : radius (walk t u) = t := by
  simp [walk,radius,abs_eq_max_neg]
  grind

lemma walk_zero_eq_end {t : ℝ} (ht : 0 ≤ t) : walk t 0 = walk t (4*t) := by
  simp [walk,abs_eq_max_neg]
  grind

lemma walk_collision {t u v : ℝ} (hu : u ∈ Icc 0 (4*t)) (hv : v ∈ Icc 0 (4*t))
    (h : walk t u = walk t v) :
    u = v ∨ (u = 4*t ∧ v = 0) ∨ (u = 0 ∧ v = 4*t) := by
  simp [walk,abs_eq_max_neg] at h
  grind

/-- First quadrant. -/
def sector : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im}

variable {m : ℕ}

def total : ℂ →L[ℝ] ℝ := Complex.reCLM + Complex.imCLM

def progress (k : Fin m) : ℂ →L[ℝ] ℝ :=
  ((4:ℝ) / m) • ((k.val:ℝ) • total + Complex.imCLM)

lemma total_eq (z) : total z = z.re + z.im := rfl

lemma progress_eq (k : Fin m) (z) :
    progress k z = (4 / m) * (k.val * total z + z.im) := rfl

/-- Encode sector number `k`. -/
def encode (k : Fin m) (z : ℂ) : ℂ := walk (total z) (progress k z)

lemma encode_lipschitz (k : Fin m) : ∃ C, LipschitzWith C (encode k) := by
  have t := total.lipschitzWith
  have u := (progress k).lipschitzWith
  have a := ((lipschitzWith_smul (2:ℝ)).comp t)
  have b := ((lipschitzWith_smul (4:ℝ)).comp t)
  have re := ((u.sub a).max ((u.sub a).neg)).sub t
  have im := (u.min (a.sub u)).max (u.sub b)
  have lip := Complex.equivRealProdCLM.symm.lipschitzWith.comp (re.prodMk im)
  exact ⟨_,lip⟩

variable [NeZero m]

lemma mile (k : Fin m) (z : ℂ) :
    progress k z * m / 4 = k.val * total z + z.im := by
  rw [progress_eq]
  have := Nat.pos_of_neZero m
  field_simp

variable {z w : ℂ}

lemma total_nonneg (hz : z ∈ sector) : 0 ≤ total z := add_nonneg hz.1 hz.2

lemma im_le_total (hz : z ∈ sector) : z.im ≤ total z := le_add_of_nonneg_left hz.1

lemma zero_of_null (hz : z ∈ sector) (h : total z = 0) : z = 0 := by
  rw [total_eq] at h
  exact Complex.ext ((add_eq_zero_iff_of_nonneg hz.1 hz.2).mp h).1
    ((add_eq_zero_iff_of_nonneg hz.1 hz.2).mp h).2

lemma progress_mem (k : Fin m) (hz : z ∈ sector) : progress k z ∈ Icc 0 (4*total z) := by
  have ht := total_nonneg hz
  constructor
  · have := hz.2
    rw [progress_eq]; positivity
  · have hk : (k.val:ℝ)+1 ≤ m := by exact_mod_cast k.isLt
    have := Nat.pos_of_neZero m
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ) by positivity)
    linear_combination 4 * mile k z + 4 * im_le_total hz +
      4 * mul_le_mul_of_nonneg_right hk ht

lemma radius_encode (k : Fin m) (hz : z ∈ sector) : radius (encode k z) = total z :=
  radius_walk (progress_mem k hz)

omit [NeZero m] in
lemma encode_zero (k : Fin m) : encode k 0 = 0 := by simp [encode,walk]; rfl

/-- Encoding is consistent at successive sector boundaries. -/
lemma encode_next (k : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    encode k ⟨0,t⟩ = encode (k+1) ⟨t,0⟩ := by
  have val : (k+1).val = (k.val+1)%m := by simp [Fin.val_add]
  simp only [encode,progress_eq,total_eq,val,zero_add,add_zero]
  rw [← add_one_mul]
  rcases (show k.val+1 ≤ m from k.isLt).eq_or_lt with h|h
  · rw [h,Nat.mod_self,Nat.cast_zero,zero_mul,mul_zero]
    rw [← Nat.cast_add_one, h]
    have := Nat.pos_of_neZero m
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact (walk_zero_eq_end ht).symm
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add_one]

def Joint (k : Fin m) (z : ℂ) (l : Fin m) (w : ℂ) : Prop :=
  l = k+1 ∧ ∃ t : ℝ, z = ⟨0,t⟩ ∧ w = ⟨t,0⟩

/-- Consecutive sectors, in the universal cyclic indexing. -/
private lemma adjacent {k l : Fin m} (hz : z ∈ sector) (hw : w ∈ sector)
    (e : total z = total w) (ht : 0 < total z)
    (n : ℕ) (hn : k.val < n) (hl : l.val = n % m)
    (h : k.val * total z + z.im = n * total z + w.im) :
    Joint k z l w := by
  have le : (k.val:ℝ) + 1 ≤ n := by exact_mod_cast hn
  have le' := mul_le_mul_of_nonneg_right le ht.le
  have le2 : (n:ℝ) ≤ (k.val:ℝ)+1 :=
    le_of_mul_le_mul_right (by linarith [im_le_total hz, hw.2]) ht
  have he : k.val + 1 = n := by exact_mod_cast le.antisymm le2
  have hz' : z.im = total z := by linarith [im_le_total hz,hw.2]
  have hw' : w.im = 0 := by linarith [hw.2]
  refine ⟨Fin.ext ?_, total z,Complex.ext ?_ hz', Complex.ext ?_ hw'⟩
  · simp [Fin.val_add,he,hl]
  · simpa [total_eq] using hz'.symm
  · rw [e]
    simp [total_eq,hw']

private lemma wrap {k l : Fin m} (hz : z ∈ sector) (hw : w ∈ sector)
    (e : total z = total w) (ht : 0 < total z)
    (ha : progress k z = 4*total z) (hb : progress l w = 0) :
    Joint k z l w := by
  apply adjacent hz hw e ht (l.val + m) (by omega) (by simp [Nat.mod_eq_of_lt l.isLt])
  rw [Nat.cast_add,add_mul,add_right_comm _ (_ * _),← mile]
  rw [e,← mile,ha,hb,e]
  ring

/-- Away from the common origin, only collisions are at gluings. -/
lemma collision {k l : Fin m} (hz : z ∈ sector) (hw : w ∈ sector)
    (h : encode k z = encode l w) :
    z = 0 ∧ w = 0 ∨ k = l ∧ z = w ∨ Joint k z l w ∨ Joint l w k z := by
  have e := (radius_encode k hz).symm.trans ((congrArg radius h).trans (radius_encode l hw))
  rcases (total_nonneg hz).eq_or_lt with ht|ht
  · exact .inl ⟨zero_of_null hz ht.symm, zero_of_null hw (ht.trans e).symm⟩
  right
  rcases walk_collision (progress_mem k hz) (v := progress l w)
      (by rw [e]; exact progress_mem l hw)
      (by unfold encode at h; rw [← e] at h; exact h) with eq|⟨a,b⟩|⟨a,b⟩
  · have hm : k.val * total z + z.im = l.val * total w + w.im := by rw [← mile,← mile,eq]
    rcases lt_trichotomy k l with lt|rfl|lt
    · rw [← e] at hm
      exact .inr (.inl (adjacent hz hw e ht _ lt (Nat.mod_eq_of_lt l.isLt).symm hm))
    · rw [e] at hm
      have := add_left_cancel hm
      exact .inl ⟨rfl,Complex.ext (by rw [total_eq,total_eq,this] at e; exact add_right_cancel e) this⟩
    · rw [e] at hm ht
      exact .inr (.inr (adjacent hw hz e.symm ht _ lt (Nat.mod_eq_of_lt k.isLt).symm hm.symm))
  · exact .inr (.inl (wrap hz hw e ht a b))
  · rw [e] at ht b
    exact .inr (.inr (wrap hw hz e.symm ht b a))

/-! ## Linear decoding -/

abbrev Quadrant := Bool × Bool

def sx (q : Quadrant) : ℂ →L[ℝ] ℝ := if q.1 then Complex.reCLM else -Complex.reCLM
def sy (q : Quadrant) : ℂ →L[ℝ] ℝ := if q.2 then Complex.imCLM else -Complex.imCLM

def InQuad (q : Quadrant) (x : ℂ) : Prop := 0 ≤ sx q x ∧ 0 ≤ sy q x

lemma exists_quad (x) : ∃ q, InQuad q x := by
  classical
  refine ⟨(decide (0 ≤ x.re),decide (0 ≤ x.im)),?_⟩
  simp [InQuad,sx,sy]
  constructor <;> split <;> simp <;> grind

def rho (q : Quadrant) : ℂ →L[ℝ] ℝ := sx q + sy q

def omega (q : Quadrant) : ℂ →L[ℝ] ℝ :=
  if q.2 then rho q - Complex.reCLM else (3:ℝ) • rho q + Complex.reCLM

private lemma quad_data {q : Quadrant} {x} (h : InQuad q x) :
    rho q x = radius x ∧ omega q x ∈ Icc 0 (4*rho q x) ∧ walk (rho q x) (omega q x) = x := by
  rw [Complex.ext_iff]
  rcases q with ⟨_|_,_|_⟩ <;>
    simp [InQuad,sx,sy,rho,omega,radius,walk,abs_eq_max_neg] at * <;> grind

def altitude (k : Fin m) (q : Quadrant) : ℂ →L[ℝ] ℝ :=
  ((m:ℝ)/4) • omega q - (k.val:ℝ) • rho q

def readout (k : Fin m) (q : Quadrant) : ℂ →L[ℝ] ℂ :=
  (rho q - altitude k q).smulRight 1 + (altitude k q).smulRight Complex.I

omit [NeZero m] in
lemma readout_eq (k : Fin m) (q x) :
    readout k q x = ⟨rho q x - altitude k q x, altitude k q x⟩ := by
  apply Complex.ext <;> simp [readout]

omit [NeZero m] in
lemma det_readout (k : Fin m) (q) : (readout k q).det = m/4 := by
  rw [det_two]
  rcases q with ⟨_|_,_|_⟩ <;>
    simp [readout_eq,altitude,rho,sx,sy,omega] <;> ring

lemma det_pos (k : Fin m) (q) : 0 < (readout k q).det := by
  have := Nat.pos_of_neZero m
  rw [det_readout]
  positivity

def cone (k : Fin m) (q : Quadrant) : Set ℂ :=
  {x | InQuad q x ∧ readout k q x ∈ sector}

omit [NeZero m] in
lemma isClosed_cone (k : Fin m) (q) : IsClosed (cone k q) :=
  ((isClosed_le continuous_const (sx q).continuous).inter
    (isClosed_le continuous_const (sy q).continuous)).inter
    (((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const Complex.continuous_im)).preimage
        (readout k q).continuous)

variable {k : Fin m} {q : Quadrant} {x : ℂ}

omit [NeZero m] in
lemma total_readout (h : x ∈ cone k q) :
    total (readout k q x) = radius x := by
  simpa [readout_eq,total_eq] using (quad_data h.1).1

lemma encode_readout (h : x ∈ cone k q) :
    encode k (readout k q x) = x := by
  have := Nat.pos_of_neZero m
  rw [encode, progress_eq, total_readout h, ← (quad_data h.1).1, readout_eq]
  convert (quad_data h.1).2.2 using 2
  simp [altitude]
  field_simp

lemma cone_cover (m : ℕ) [NeZero m] (x : ℂ) :
    ∃ b : Fin m × Quadrant, x ∈ cone b.1 b.2 := by
  classical
  obtain ⟨q,hq⟩ := exists_quad x
  obtain ⟨hu,hv⟩ := (quad_data hq).2.1
  have hm := Nat.pos_of_neZero m
  have high : m/4 * omega q x ≤ (↑(m-1 : ℕ)+1)*rho q x := by
    rw [Nat.cast_sub hm,Nat.cast_one,sub_add_cancel]
    linear_combination (m/4) * hv
  have ex : ∃ k : ℕ, m/4 * omega q x ≤ (k+1)*rho q x := ⟨_,high⟩
  let k := Nat.find ex
  have hk : k < m := lt_of_le_of_lt (Nat.find_min' ex high) (by omega)
  refine ⟨(⟨k,hk⟩,q),hq,?_⟩
  simp only [readout_eq,sector,mem_ofPred_eq,altitude]
  change 0 ≤ rho q x - (m/4 * omega q x - k*rho q x) ∧
    0 ≤ m/4 * omega q x - k*rho q x
  refine ⟨by linear_combination Nat.find_spec ex, sub_nonneg.mpr ?_⟩
  rcases Nat.eq_zero_or_pos k with h|h
  · rw [h,Nat.cast_zero,zero_mul]
    positivity
  have := lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  rw [Nat.cast_sub h,Nat.cast_one,sub_add_cancel] at this
  exact this.le

private lemma strict {x : ℂ} (h : x ∈ sector)
    (hn : x ∉ {z | z.re = 0} ∪ {z | z.im = 0}) : 0 < x.re ∧ 0 < x.im :=
  ⟨h.1.lt_of_ne' (fun e => hn (.inl e)), h.2.lt_of_ne' (fun e => hn (.inr e))⟩

private lemma cone_lines (k : Fin m) (q : Quadrant) :
    Lines {x ∈ cone k q | ¬(cone k q ∈ 𝓝 x ∧
        0 < (readout k q x).re ∧ 0 < (readout k q x).im)} := by
  have base := Lines.re.union Lines.im
  have pre : Lines (readout k q ⁻¹' ({z | z.re = 0} ∪ {z | z.im = 0})) := by
    simpa using base.preimage 0 (det_pos k q).ne'
  apply (base.union pre).mono
  rintro x ⟨⟨⟨hr,hi⟩,hx⟩,no⟩
  by_contra bad
  rw [mem_union,mem_union,mem_preimage] at bad
  obtain ⟨⟨br,bi⟩,bn⟩ := And.imp_left not_or.mp (not_or.mp bad)
  obtain ⟨a,b⟩ := strict hx bn
  apply no
  refine ⟨?_,a,b⟩
  have ar : 0 < sx q x := hr.lt_of_ne' (by unfold sx; split <;> simpa using br)
  have ai : 0 < sy q x := hi.lt_of_ne' (by unfold sy; split <;> simpa using bi)
  have c := (readout k q).continuous
  filter_upwards [(sx q).continuous.continuousAt.eventually (eventually_gt_nhds ar),
    (sy q).continuous.continuousAt.eventually (eventually_gt_nhds ai),
    (Complex.continuous_re.comp c).continuousAt.eventually (eventually_gt_nhds a),
    (Complex.continuous_im.comp c).continuousAt.eventually (eventually_gt_nhds b)]
    using fun _ e f g h => ⟨⟨e.le,f.le⟩,g.le,h.le⟩

lemma lines (m : ℕ) [NeZero m] :
    Lines {x | ¬ ∃ (k : Fin m) (q : Quadrant),
      cone k q ∈ 𝓝 x ∧ 0 < (readout k q x).re ∧ 0 < (readout k q x).im} := by
  apply (Lines.iUnion fun b : Fin m × Quadrant => cone_lines b.1 b.2).mono
  intro x hx
  obtain ⟨b,hb⟩ := cone_cover m x
  exact mem_iUnion.mpr ⟨b,hb,fun h => hx ⟨_,_,h⟩⟩

end Fan

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
