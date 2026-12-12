module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Compact
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Height

/-! Translations and dilations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped Pointwise
lemma width_shift (s : Finset Plane) (z : Plane) :
    width (s.image (z + ·)) = width s := by
  rw [← PeriodRelations.TensorCost.width_translate s z]
  congr 1
  ext
  simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image, exists_eq_left]

open Cap MeasureTheory in
lemma width_scale (s : Finset Plane) {g : ℝ} (hg : 0 ≤ g) :
    width (s.image (g • ·)) = g * width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [PeriodRelations.TensorCost.width_empty]
  rw [width_eq, width_eq, mul_left_comm g, ← integral_const_mul g]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change support _ x = g * support s x
  rw [support, support, dite_eq_left hs, dite_eq_left (hs.image _), Finset.sup'_image,
    Finset.mul₀_sup' hg]
  simp [real_inner_smul_left]

namespace Thermal
variable {t u g : ℝ}

def resize (P : Thermal t) (hg : 0 < g) (hu : u = g * t) (f : Plane → Plane)
    (hd : ∀ a b, dist (f a) (f b) ≤ g⁻¹ * dist a b)
    (hw : ∀ s : Finset Plane, width (s.image f) = g⁻¹ * width s) :
    Thermal u where
  tpos := hu.symm ▸ mul_pos hg P.tpos
  ρ L x := P.ρ (L.map f) x ^ g
  nonneg L x := Real.rpow_nonneg (P.nonneg ..) _
  pos L _ h := Real.rpow_pos_of_pos (P.pos _ h) _
  zero L := by rw [P.zero, Real.zero_rpow hg.ne']
  smul L x c := by
    rw [P.smul, Real.mul_rpow (by positivity) (P.nonneg ..),
      ← Real.rpow_mul (norm_nonneg _), mul_comm t, ← hu]
  continuous L := (P.continuous _).rpow_const fun _ => .inr hg.le
  prod L x := by
    rw [Layout.map_pi, P.prod, Real.finsetProd_rpow _ _ (fun i _ => P.nonneg ..)]
  kernel := by
    intro X Y _ _ _ _ LX LY M a b h hop y
    have ht := h.map f (inv_pos.mpr hg).le hd
    rw [Layout.map_prod] at ht
    apply (Real.rpow_le_rpow (P.nonneg ..) (P.kernel ht hop y) hg.le).trans
    have := hop.1
    rw [Real.mul_rpow (by positivity) (P.nonneg ..), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul this, mul_comm t, ← hu,
      mul_comm (g⁻¹ * a), mul_inv_cancel_left₀ hg.ne']
  sum := by
    intro X _ _ s L I _ hs hL x
    have hw' : g * (width s + u)⁻¹ = (width (s.image f) + t)⁻¹ := by
      rw [← inv_inv g, ← mul_inv, mul_add, hu, inv_mul_cancel_left₀ hg.ne', hw]
    simp only [← Real.rpow_mul (P.nonneg ..), hw']
    refine P.sum (hs.image f) ?_ x
    simpa [Layout.supp_map] using Set.image_mono (f := f) hL
  direct := by
    intro X _ _ s L I _ x hx hs hL
    have hw' : g * (width s + u/2)⁻¹ = (width (s.image f) + t/2)⁻¹ := by
      rw [← inv_inv g, ← mul_inv, mul_add, hu, mul_div_assoc,
        inv_mul_cancel_left₀ hg.ne', hw]
    simp only [← Real.rpow_mul (P.nonneg ..), hw']
    refine P.direct ?_ (hs.image f) ?_
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact fun i j x y h => hx b hb i j x y (h b rfl)
    · simpa [Layout.supp_map] using Set.image_mono (f := f) hL

def translate (P : Thermal t) (z : Plane) : Thermal t :=
  P.resize (show (0:ℝ)<1 by norm_num) (one_mul t).symm (z + ·)
    (by simp) (fun s => by rw [width_shift, inv_one, one_mul])

def dilate (P : Thermal t) (hg : 0 < g) (hu : u = g * t) : Thermal u :=
  P.resize hg hu (g⁻¹ • ·)
    (fun a b => by rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hg).le])
    (fun s => width_scale s (inv_pos.mpr hg).le)

variable {X : Type} [Finite X] [Nonempty X]

lemma translate_ρ (P : Thermal t) (z) (L : Layout Plane X) (x) :
    (P.translate z).ρ L x = P.ρ (L.map (z + ·)) x :=
  Real.rpow_one _

lemma translate_log (P : Thermal t) (z) (L : Layout Plane X) (x) :
    (P.translate z).log L x = P.log (L.map (z + ·)) x := by
  simp [log, translate_ρ]

lemma dilate_ρ (P : Thermal t) (hg : 0 < g) (hu : u = g * t) (L : Layout Plane X) (x) :
    (P.dilate hg hu).ρ L x = P.ρ (L.map (g⁻¹ • ·)) x ^ g := rfl

lemma dilate_log (P : Thermal t) (hg : 0 < g) (hu : u = g * t) (L : Layout Plane X) (x) :
    (P.dilate hg hu).log L x = g * P.log (L.map (g⁻¹ • ·)) x := by
  by_cases h : x = 0
  · simp [h, log, zero]
  · exact Real.log_rpow (P.pos _ h) _

lemma continuous_translate (z : Plane) : Continuous (fun P : Thermal t => P.translate z) := by
  apply continuous_iff.mpr
  intros
  simp only [translate_ρ]
  exact continuous_ρ continuous_id _ continuous_const

lemma continuous_dilate (hg : 0 < g) (hu : u = g * t) :
    Continuous (fun P : Thermal t => P.dilate hg hu) :=
  continuous_iff.mpr fun _ _ => (continuous_ρ continuous_id _ continuous_const).rpow_const fun _ => .inr hg.le

end Thermal

variable {t u g : ℝ} {P : Thermal t} {v : Profile} {σ : ℂ → ℂ} {K : Subfield ℂ}

lemma ProfileBound.translate (h : ProfileBound P v σ K) (hv : Stable v) (z : Plane) :
    ProfileBound (P.translate z) v σ K where
  upper L _ hx := by
    rw [P.translate_ρ, ← hv L _ z]
    exact h.upper _ hx
  kernel LX LY _ hm _ hop y := by
    rw [P.translate_ρ, P.translate_ρ, ← hv (LX.prod LY) _ z, Layout.map_prod]
    exact h.kernel _ _ hm hop y

lemma ProfileBound.dilate (h : ProfileBound P v σ K) (hg : 0 < g) (hu : u = g * t)
    (hv : ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      v.ρ (L.map (g⁻¹ • ·)) x ^ g = v.ρ L x) :
    ProfileBound (P.dilate hg hu) v σ K where
  upper L _ hx := by
    rw [P.dilate_ρ, ← hv L]
    refine (Real.rpow_le_rpow (P.nonneg ..) (h.upper _ hx) hg.le).trans ?_
    rw [Real.mul_rpow (v.nonneg ..) (Real.rpow_nonneg (eu_nonneg _) _),
        ← Real.rpow_mul (eu_nonneg _), mul_comm t, ← hu]
  kernel LX LY _ hm _ hop y := by
    rw [P.dilate_ρ, P.dilate_ρ, ← hv (LX.prod LY), Layout.map_prod]
    refine (Real.rpow_le_rpow (P.nonneg ..) (h.kernel _ (LY.map (g⁻¹ • ·)) hm hop y) hg.le).trans ?_
    rw [Real.mul_rpow (mul_nonneg (v.nonneg ..) (Real.rpow_nonneg hop.1 _)) (P.nonneg ..),
        Real.mul_rpow (v.nonneg ..) (Real.rpow_nonneg hop.1 _), ← Real.rpow_mul hop.1, mul_comm t, ← hu]

lemma tp_hom {S X : Type} [Dist S] {L : Layout S X} {x} {p} (h : TP L x p)
    {F : Type*} [FunLike F ℂ ℂ] [RingHomClass F ℂ ℂ] (f : F) :
    TP L (f ∘ x) p := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨I,_,U,c,g,r⟩ := hn
  refine ⟨I, inferInstance, fun i => f ∘ U i, c, fun i => ?_, ?_⟩
  · obtain ⟨W,c',s⟩ := g i
    refine ⟨W,c',?_⟩
    convert s.hom f using 1
    · ext; simp [Wires.tensor, wire]
    · rfl
  · rw [show tpow (f ∘ x) n = f ∘ tpow x n by ext; simp [tpow], r]
    ext; simp

open scoped ComplexConjugate

private lemma conj_mv {X Y : Type} [Fintype Y] (M : Matrix X Y ℂ) (y) :
    conj ∘ (M *ᵥ y) = M.map conj *ᵥ (conj ∘ y) := by
  ext; simp [Matrix.mulVec, dotProduct]

def Thermal.conjugate (P : Thermal t) : Thermal t where
  tpos := P.tpos
  ρ L x := P.ρ L (conj ∘ x)
  nonneg L x := P.nonneg ..
  pos L x hx := P.pos _ fun h => hx (by ext i; simpa using congrFun h i)
  zero L := by simpa [Function.comp_def] using! P.zero L
  smul L x c := by
    rw [show conj ∘ (c • x) = conj c • (conj ∘ x) by ext; simp, P.smul]; simp
  continuous L := (P.continuous _).comp (by unfold Function.comp; fun_prop)
  prod L x := by
    rw [show conj ∘ tpi x = tpi (fun i => conj ∘ x i) by ext; simp, P.prod]
  kernel h hop y := by
    rw [conj_mv]
    exact P.kernel (tp_hom h conj) hop.conj_map _
  sum hs hL x := by
    rw [show conj ∘ (∑ i, x i) = ∑ i, conj ∘ x i by ext; simp]
    exact P.sum hs hL _
  direct := by
    intro X _ _ s L I _ x hx hs hL
    rw [show conj ∘ (∑ i, x i) = ∑ i, conj ∘ x i by ext; simp]
    refine P.direct ?_ hs hL
    intro a ha i j x y e he hf
    exact hx a ha i j x y e (by simpa using he) (by simpa using hf)

lemma Thermal.conjugate_ρ (P : Thermal t) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x) :
    P.conjugate.ρ L x = P.ρ L (conj ∘ x) := rfl

lemma Thermal.continuous_conjugate : Continuous (fun P : Thermal t => P.conjugate) :=
  continuous_iff.mpr fun _ _ => continuous_ρ continuous_id _ continuous_const

lemma ProfileBound.conjugate (h : ProfileBound P v σ K) :
    ProfileBound P.conjugate v (conj ∘ σ) K where
  upper L x hx := by
    change _ ≤ _ * eu (conj ∘ σ ∘ x) ^ t
    rw [P.conjugate_ρ, show conj ∘ ((conj ∘ σ) ∘ x) = σ ∘ x by ext; simp,
      eu_conj]
    exact h.upper L hx
  kernel LX LY M hm _ hop y := by
    have hop' := hop.conj_map
    have e : (M.map (conj ∘ σ)).map conj = M.map σ := by ext; simp
    rw [e] at hop'
    rw [P.conjugate_ρ, conj_mv, e]
    exact h.kernel LX LY hm hop' _

lemma ProfileBound.congr (h : ProfileBound P v σ K) {σ' : ℂ → ℂ} (e : ∀ x ∈ K, σ x = σ' x) :
    ProfileBound P v σ' K where
  upper L x hx := by
    rw [← show σ ∘ x = σ' ∘ x from funext fun i => e _ (hx i)]
    exact h.upper L hx
  kernel LX LY M hm _ hop y := by
    rw [← show M.map σ = M.map σ' by ext i j; exact e _ (hm i j)] at hop ⊢
    exact h.kernel LX LY hm hop y

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
