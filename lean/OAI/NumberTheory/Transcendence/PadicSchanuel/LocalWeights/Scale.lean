module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.TensorPowers
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Ultralimit
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Motion

/-!
# Scaling and restriction of nonarchimedean thermal prices

Translation and dilation act on the tensor layout and carry the
price bounds with them. An isometric field map restricts these
prices along an extension of scalars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

variable {F : Type} [Field F]

lemma TensorSupplyBound.map {X : Type} [Finite X] {L : Layout Plane X} {x : X → F} {a} (h : TensorSupplyBound L x a)
    (f : Plane → Plane) {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ a b, dist (f a) (f b) ≤ d * dist a b)
    (hw : ∀ s : Finset Plane, width (s.image f) = d * width s) :
    TensorSupplyBound (L.map f) x (d * a) := by
  obtain ⟨s,hs,hL,p,J,_,z,W,b,e,w⟩ := h
  refine ⟨s.image f,hs.image _,?_,d*p,J,inferInstance,z,fun i => (W i).map f,?_,e,
    fun i => ⟨((W i).cost_map_le f hf).trans (mul_le_mul_of_nonneg_left (w i).1 hd),?_⟩⟩
  · simpa [Layout.supp_map] using Set.image_mono (f := f) hL
  · rw [hw,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left b hd
  · rw [(W i).layout_map f]
    exact (w i).2.map f

variable [UltrametricAbsoluteValue F]

section

namespace NonarchimedeanPrice
variable {t u g : ℝ}

def resize (P : NonarchimedeanPrice F t) (hg : 0 < g) (hu : u = g * t) (f : Plane → Plane)
    (hd : ∀ a b, dist (f a) (f b) ≤ g⁻¹ * dist a b)
    (hw : ∀ s : Finset Plane, width (s.image f) = g⁻¹ * width s) :
    NonarchimedeanPrice F u where
  tpos := hu.symm ▸ mul_pos hg P.tpos
  ρ L x := P.ρ (L.map f) x ^ g
  nonneg L x := Real.rpow_nonneg (P.nonneg ..) _
  prod L x := by
    rw [Layout.map_pi, P.prod, Real.finsetProd_rpow _ _ (fun i _ => P.nonneg ..)]
  batch := by
    intro X Y _ _ _ _ LX LY M a h y
    have ht := h.map f (inv_pos.mpr hg).le hd hw
    rw [Layout.map_prod] at ht
    apply (Real.rpow_le_rpow (P.nonneg ..) (P.batch ht y) hg.le).trans
    have := matrixMaxNorm_nonneg M
    rw [Real.mul_rpow (by positivity) (P.nonneg ..), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul this, mul_comm t, ← hu,
      mul_comm (g⁻¹ * a), mul_inv_cancel_left₀ hg.ne']
  sum := by
    intro X _ _ s L I _ hs hL v hv hwv x
    have eq : g * v⁻¹ = (g⁻¹ * v)⁻¹ := by rw [mul_inv, inv_inv]
    simp only [← Real.rpow_mul (P.nonneg ..), eq]
    refine P.sum (hs.image f) ?_ (by positivity) ?_ x
    · simpa [Layout.supp_map] using Set.image_mono (f := f) hL
    · rw [hw]; gcongr
  direct := by
    intro X _ _ s L I _ x hx hs hL hw'
    have eq : g * (width s)⁻¹ = (width (s.image f))⁻¹ := by rw [hw,mul_inv,inv_inv]
    simp only [← Real.rpow_mul (P.nonneg ..), eq]
    refine P.direct ?_ (hs.image f) ?_ (by rw [hw]; positivity)
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact fun i j x y h => hx b hb i j x y (h b rfl)
    · simpa [Layout.supp_map] using Set.image_mono (f := f) hL

def translate (P : NonarchimedeanPrice F t) (z : Plane) : NonarchimedeanPrice F t :=
  P.resize (show (0:ℝ)<1 by norm_num) (one_mul t).symm (z + ·)
    (by simp) (fun s => by rw [width_shift, inv_one, one_mul])

def dilate (P : NonarchimedeanPrice F t) (hg : 0 < g) (hu : u = g * t) : NonarchimedeanPrice F u :=
  P.resize hg hu (g⁻¹ • ·)
    (fun a b => by rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hg).le])
    (fun s => width_scale s (inv_pos.mpr hg).le)

variable {X : Type} [Finite X] [Nonempty X]

lemma translate_ρ (P : NonarchimedeanPrice F t) (z) (L : Layout Plane X) (x) :
    (P.translate z).ρ L x = P.ρ (L.map (z + ·)) x :=
  Real.rpow_one _

lemma translate_log (P : NonarchimedeanPrice F t) (z) (L : Layout Plane X) (x) :
    (P.translate z).log L x = P.log (L.map (z + ·)) x := by
  simp [log, translate_ρ]

lemma dilate_ρ (P : NonarchimedeanPrice F t) (hg : 0 < g) (hu : u = g * t) (L : Layout Plane X) (x) :
    (P.dilate hg hu).ρ L x = P.ρ (L.map (g⁻¹ • ·)) x ^ g := rfl

lemma dilate_log (P : NonarchimedeanPrice F t) (hg : 0 < g) (hu : u = g * t) (L : Layout Plane X) (x) :
    (P.dilate hg hu).log L x = g * P.log (L.map (g⁻¹ • ·)) x := by
  by_cases h : x = 0
  · simp [h, log, zero]
  · exact Real.log_rpow (P.pos _ h) _

lemma continuous_translate (z : Plane) : Continuous (fun P : NonarchimedeanPrice F t => P.translate z) := by
  apply continuous_iff.mpr
  intros
  simp only [translate_ρ]
  exact continuous_const_ρ t _ _

lemma continuous_dilate (hg : 0 < g) (hu : u = g * t) :
    Continuous (fun P : NonarchimedeanPrice F t => P.dilate hg hu) :=
  continuous_iff.mpr fun _ _ => (continuous_const_ρ t _ _).rpow_const fun _ => .inr hg.le

end NonarchimedeanPrice

variable {t u g : ℝ} {P : NonarchimedeanPrice F t} {v : Profile} {σ : ℂ → F} {K : Subfield ℂ}

lemma LocalProfileBound.translate (h : LocalProfileBound P v σ K) (hv : Stable v) (z : Plane) :
    LocalProfileBound (P.translate z) v σ K where
  upper L _ hx := by
    rw [P.translate_ρ, ← hv L _ z]
    exact h.upper _ hx

lemma LocalProfileBound.dilate (h : LocalProfileBound P v σ K) (hg : 0 < g) (hu : u = g * t)
    (hv : ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      v.ρ (L.map (g⁻¹ • ·)) x ^ g = v.ρ L x) :
    LocalProfileBound (P.dilate hg hu) v σ K where
  upper L _ hx := by
    rw [P.dilate_ρ, ← hv L]
    refine (Real.rpow_le_rpow (P.nonneg ..) (h.upper _ hx) hg.le).trans ?_
    rw [Real.mul_rpow (v.nonneg ..) (Real.rpow_nonneg (vectorSupNorm_nonneg _) _),
        ← Real.rpow_mul (vectorSupNorm_nonneg _), mul_comm t, ← hu]

end

namespace NonarchimedeanPrice
variable [Nonempty (ℂ →+* F)]
variable {S X Y : Type} [Finite X] [Nonempty X]
variable {t : ℝ} (P : NonarchimedeanPrice F t)

lemma move [DecidableEq X] {L M : Layout Plane X} {a}
    (h : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a) (x) :
    P.ρ L x ≤ 2 ^ a * P.ρ M x := by
  cases nonempty_fintype X
  let f := Classical.arbitrary (ℂ →+* F)
  have r : (1 : Matrix X X ℂ).map f = 1 := by ext; simp [Matrix.one_apply]
  simpa only [r, Matrix.one_mulVec, Real.one_rpow, mul_one] using
    P.kernel_hom h f (b := 1) (by rw [r]; exact EntrywiseNormBound.one) x

lemma log_move [DecidableEq X] {L M : Layout Plane X} {a}
    (h : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a) (x) :
    |P.log L x - P.log M x| ≤ a * Real.log 2 := by
  have log_sub_le {L M : Layout Plane X} (k : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a)
      {y} (hy : y ≠ 0) : P.log L y - P.log M y ≤ a * Real.log 2 := by
    rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, P.exp_log L hy, P.exp_log M hy,
      mul_comm a, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact P.move k _
  have sym : TP (M.prod L) (vec (1 : Matrix X X ℂ)) a := by
    apply (h.pull (M := M.prod L) (f := Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩)).congr
    intro p; simp [vec, Matrix.one_apply, eq_comm]
  by_cases hx : x = 0
  · simp only [hx, log, zero, sub_self, abs_zero]
    exact (abs_nonneg _).trans (abs_sub_le_iff.mpr ⟨log_sub_le h one_ne_zero, log_sub_le sym one_ne_zero⟩)
  exact abs_sub_le_iff.mpr ⟨log_sub_le h hx, log_sub_le sym hx⟩

lemma log_motion (L : Layout S X) (f g : S → Plane) {d} (hd : ∀ s ∈ L.supp, dist (f s) (g s) ≤ d)
    (x) :
    |P.log (L.map f) x - P.log (L.map g) x| ≤ d * bits X * Real.log 2 :=
  P.log_move (tp_motion_le L f g hd) x

lemma log_move_leg [Finite Y] [Nonempty Y] (L : Layout Plane X) (a b : Plane) (x) :
    |P.log (L.prod (Layout.atom a Y)) x - P.log (L.prod (Layout.atom b Y)) x| ≤
      dist a b * bits Y * Real.log 2 :=
  P.log_move (tp_move_leg L a b) x

omit P in
lemma continuous_translate_joint {I : Type*} [TopologicalSpace I] {f : I → NonarchimedeanPrice F t} {z : I → Plane}
    (hf : Continuous f) (hz : Continuous z) :
    Continuous (fun i => (f i).translate (z i)) := by
  apply continuous_iff.mpr
  intro X _ _ L x
  simp only [translate_ρ]
  by_cases hx : x = 0
  · simp [hx, zero, continuous_const]
  suffices c : Continuous (fun i => (f i).log (L.map (z i + ·)) x) by
    simpa only [exp_log _ _ hx] using c.rexp
  rw [continuous_iff_continuousAt]
  intro i
  apply ((continuous_log t (L.map (z i + ·)) x).continuousAt.tendsto.comp
    (hf.tendsto i)).congr_dist
  apply squeeze_zero (fun j => dist_nonneg) (g := fun j => dist (z i) (z j) * bits X * Real.log 2)
  · intro j
    rw [Real.dist_eq]
    exact (f j).log_motion L _ _ (fun s _ => (dist_add_right ..).le) x
  · simpa using ((((tendsto_const_nhds (x := z i)).dist (hz.tendsto i)).mul_const
      (bits X)).mul_const (Real.log 2))

end NonarchimedeanPrice

section Restrict

variable {E : Type} [Field E] [UltrametricAbsoluteValue E]
  {H : Type*} [FunLike H E F] [RingHomClass H E F] (f : H)

omit [RingHomClass H E F] in
lemma vectorSupNorm_map (hn : ∀ z, ν (f z) = ν z)
    {X : Type} [Fintype X] (x : X → E) :
    vectorSupNorm (f ∘ x) = vectorSupNorm x := by simp [tendsto_vectorSupNorm,Function.comp_def,hn]

variable {t : ℝ}

def NonarchimedeanPrice.restrict (hn : ∀ z, ν (f z) = ν z)
    (P : NonarchimedeanPrice F t) : NonarchimedeanPrice E t where
  tpos := P.tpos
  ρ L x := P.ρ L (f ∘ x)
  nonneg L x := P.nonneg ..
  prod L x := by
    rw [show f ∘ tpi x = tpi (fun i => f ∘ x i) from by ext; simp, P.prod]
  batch := by
    intro X Y _ _ _ _ LX LY M a h y
    have e : matrixMaxNorm (M.map f) = matrixMaxNorm M := vectorSupNorm_map f hn (vec M)
    rw [show f ∘ (M *ᵥ y) = M.map f *ᵥ (f ∘ y) from by ext; simp [Matrix.mulVec,dotProduct],
        ← e]
    exact P.batch (h.hom f) _
  sum hs hL _ hu hw x := by
    rw [show f ∘ ∑ i, x i = ∑ i, f ∘ x i from by ext; simp]
    exact P.sum hs hL hu hw _
  direct := by
    intro X _ _ s L I _ x hx hs hL hw
    rw [show f ∘ ∑ i, x i = ∑ i, f ∘ x i from by ext; simp]
    refine P.direct ?_ hs hL hw
    intro a ha i j x y e hi hj
    exact hx a ha i j x y e (fun h => hi (by simp [h])) (fun h => hj (by simp [h]))

lemma NonarchimedeanPrice.restrict_ρ (hn : ∀ z, ν (f z) = ν z)
    (P : NonarchimedeanPrice F t) {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x) :
    (P.restrict f hn).ρ L x = P.ρ L (f ∘ x) := rfl

lemma NonarchimedeanPrice.continuous_restrict (hn : ∀ z, ν (f z) = ν z) :
    Continuous (fun P : NonarchimedeanPrice F t => P.restrict f hn) :=
  continuous_iff.mpr fun _ _ => continuous_const_ρ t _ _

lemma localProfileBound_restrict_iff (hn : ∀ z, ν (f z) = ν z)
    (P : NonarchimedeanPrice F t) (v : Profile) (σ : ℂ → E) (K : Subfield ℂ) :
    LocalProfileBound (P.restrict f hn) v σ K ↔ LocalProfileBound P v (f ∘ σ) K := by
  constructor
  · exact fun h => ⟨fun L x hx => by
      rw [Function.comp_assoc, vectorSupNorm_map f hn]
      exact h.upper L hx⟩
  · exact fun h => ⟨fun L x hx => by
      rw [← vectorSupNorm_map f hn]
      exact h.upper L hx⟩

end Restrict

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
