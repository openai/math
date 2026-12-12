module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.DirectSum

/-!
## Extending along the embedding by continuity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma dense (σ : K →+* ℂ) (hI : Complex.I ∈ K) : DenseRange σ := by
  let i : K := ⟨_,hI⟩
  have hi : i ^ 2 = -1 := Subtype.ext Complex.I_sq
  obtain ⟨u,hu⟩ : ∃ u, σ u = Complex.I := by
    have h : σ i ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [hi]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact ⟨_,h⟩
    · exact ⟨-i,by rw [map_neg,h,neg_neg]⟩
  intro z
  rw [← Complex.re_add_im z]
  refine Rat.denseRange_cast.induction_on₂ ?_ ?_ z.re z.im
  · exact isClosed_closure.preimage (by fun_prop)
  · exact fun x y => subset_closure ⟨x + y*u,by simp [hu]⟩

private lemma extend_aux {A B : Type} [NormedAddCommGroup B] {e : A → B}
    (he : DenseRange e) {g : B → ℝ} (hg : Tendsto g (𝓝 0) (𝓝 0)) {f : A → ℝ}
    (hf : ∀ x y, dist (f x) (f y) ≤ g (e x - e y)) :
    ∃ F : B → ℝ, Continuous F ∧ ∀ x, F (e x) = f x := by
  let := UniformSpace.comap e inferInstance
  have ie : IsUniformInducing e := ⟨rfl⟩
  have sub : Tendsto (fun x : A × A => e x.1 - e x.2) (uniformity A) (𝓝 0) := by
    have h := ie.uniformContinuous
    unfold UniformContinuous at h
    rw [uniformity_eq_comap_nhds_zero_swapped B, tendsto_comap_iff] at h
    exact h
  have uc : UniformContinuous f := by
    apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => hf ..) (hg.comp sub)
  exact ⟨_, (uniformContinuous_uniformly_extend ie he uc).continuous,
    uniformly_extend_of_ind ie he uc⟩

variable {σ : K →+* ℂ}

lemma dense_vec (hd : DenseRange σ) (X : Type) :
    DenseRange (fun x : X → K => σ ∘ x) := DenseRange.piMap fun _ => hd

lemma LocalPrice.ext_On (P : LocalPrice v (some σ) t) (hd : DenseRange σ)
    (hr : P.TriangleBound) [Finite X] [Nonempty X] (L : Layout Plane X) :
    ∃ F : (X → ℂ) → ℝ, Continuous F ∧ ∀ x : X → K, F (σ ∘ x) = P.ρ L x := by
  let := Fintype.ofFinite X
  let s := L.finite_supp.toFinset
  have hs : L.supp ⊆ s := by simp [s]
  let C : ℝ := 2 ^ (v.overhead s * bits X)
  let u := width s + t
  have hu : 0 < u := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg _) P.tpos
  let g (z : X → ℂ) := (C * eu z ^ t) ^ u⁻¹
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have z : g 0 = 0 := by
      simp [g,Real.zero_rpow P.tpos.ne',Real.zero_rpow (inv_pos.mpr hu).ne']
    rw [← z]
    have := P.tpos
    have h : Continuous g := by unfold g; fun_prop (disch := positivity)
    exact h.tendsto 0
  let f x := P.ρ L x ^ u⁻¹
  have sub (x y : X → K) : f x - f y ≤ g ((σ ∘ x) - (σ ∘ y)) := by
    have h := hr hu le_rfl hs (x-y) y
    rw [sub_add_cancel] at h
    refine (sub_le_iff_le_add.mpr h).trans ?_
    unfold g
    rw [show (σ ∘ x) - (σ ∘ y) = σ ∘ (x-y) by ext; simp]
    refine Real.rpow_le_rpow (P.nn ..) ((P.upper ..).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (v.bound_any hs _)
      (Real.rpow_nonneg (eu_nonneg _) _)
  have bound (x y) : dist (f x) (f y) ≤ g ((σ ∘ x) - (σ ∘ y)) := by
    rw [Real.dist_eq, abs_le']
    refine ⟨sub x y, ?_⟩
    unfold g
    rw [neg_sub, ← neg_sub (σ ∘ y), eu_neg]
    exact sub y x
  obtain ⟨F,hF,eF⟩ := extend_aux (dense_vec hd X) hg bound
  refine ⟨fun z => F z ^ u, hF.rpow_const (fun _ => .inr hu.le), fun x => ?_⟩
  simp only [eF]
  exact Real.rpow_inv_rpow (P.nn ..) hu.ne'

structure Lens (P : LocalPrice v (some σ) t) where
  dense : DenseRange σ
  reliable : P.TriangleBound
  view {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) : (X → ℂ) → ℝ
  cont {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) : Continuous (view L)
  agree {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K) :
    view L (σ ∘ x) = P.ρ L x

lemma lens_exists (P : LocalPrice v (some σ) t) (hd : DenseRange σ)
    (hr : P.TriangleBound) : Nonempty (Lens P) := by
  choose f hc he using fun (X : Type) (_ : Finite X) (_ : Nonempty X) (L : Layout Plane X) =>
    P.ext_On hd hr L
  exact ⟨⟨hd,hr,@f,@hc,@he⟩⟩

namespace Lens
variable {P : LocalPrice v (some σ) t} (F : Lens P)

section
variable [Finite X] [Nonempty X] (L : Layout Plane X)

lemma zero : F.view L 0 = 0 := by
  rw [show (0 : X → ℂ) = σ ∘ (0 : X → K) by ext; simp,F.agree,P.zero]

lemma nn (x) : 0 ≤ F.view L x := by
  refine (dense_vec F.dense X).induction_on x
    (isClosed_le continuous_const (F.cont L)) (fun y => ?_)
  simpa only [F.agree] using P.nn L y

lemma lower (x) (i : X) : ‖x i‖ ^ t ≤ F.view L x := by
  refine (dense_vec F.dense X).induction_on x
    (isClosed_le ((continuous_apply i).norm.rpow_const fun _ => .inr P.tpos.le) (F.cont L))
    (fun y => ?_)
  simpa only [F.agree,Function.comp_apply] using P.lower L y i

lemma pos {x} (hx : x ≠ 0) : 0 < F.view L x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _).trans_le (F.lower L x i)

lemma smul (x) (a : ℂ) : F.view L (a • x) = ‖a‖ ^ t * F.view L x := by
  let h := (F.dense.prodMap (dense_vec F.dense X))
  suffices ∀ p : ℂ × (X → ℂ), F.view L (p.1 • p.2) = ‖p.1‖ ^ t * F.view L p.2 from this (a,x)
  intro p
  refine h.induction_on p (isClosed_eq
    ((F.cont L).comp (continuous_fst.smul continuous_snd))
    ((continuous_fst.norm.rpow_const (fun _ => .inr P.tpos.le)).mul
      ((F.cont L).comp continuous_snd))) ?_
  rintro ⟨b,y⟩
  change F.view L (σ b • (σ ∘ y)) = _
  simp only [Prod.map_fst,Prod.map_snd]
  rw [show σ b • (σ ∘ y) = σ ∘ (b • y) by ext; simp,F.agree,F.agree,P.smul]

end

lemma prod [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (L : ∀ i, Layout Plane (A i)) (x) :
    F.view (Layout.pi L) (tpi x) = ∏ i, F.view (L i) (x i) := by
  refine (DenseRange.piMap fun i => dense_vec F.dense (A i)).induction_on x
    (isClosed_eq ((F.cont _).comp ?_)
      (continuous_finsetProd _ fun i _ => (F.cont _).comp (continuous_apply i))) ?_
  · unfold tpi
    fun_prop
  · intro y
    change F.view _ (tpi fun i => σ ∘ y i) = ∏ i, F.view _ (σ ∘ y i)
    rw [show tpi (fun i => σ ∘ y i) = σ ∘ tpi y by ext; simp]
    simp only [F.agree,P.prod]

lemma pow [Finite X] [Nonempty X] (L : Layout Plane X) (x) (n : ℕ) :
    F.view (L.pow n) (tpow x n) = F.view L x ^ n := by
  rw [F.prod]; simp

end Lens

lemma quote_points (hd : DenseRange σ) :
    ∃ d : ℕ → ℂ → K, (∀ n, d n 0 = 0) ∧ ∀ z, Tendsto (fun n => σ (d n z)) atTop (𝓝 z) := by
  choose x hx h using fun z => mem_closure_iff_seq_limit.mp (hd z)
  choose g hg using hx
  refine ⟨fun n z => if z = 0 then 0 else g z n, by simp, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · simpa [hz,hg] using h z

namespace Lens
variable {P : LocalPrice v (some σ) t} (F : Lens P)

variable [Finite X] [Nonempty X] [Fintype I]

lemma sum_transfer (x : I → X → ℂ) (hu : 0 < u)
    (R : ℝ → ℝ → Prop)
    (hc : IsClosed {p : ℝ × ℝ | R p.1 p.2})
    (h : ∀ y : I → X → K, (∀ i j, x i j = 0 → y i j = 0) →
      R (P.ρ LX (∑ i, y i) ^ u⁻¹) (∑ i, P.ρ LX (y i) ^ u⁻¹)) :
    R (F.view LX (∑ i, x i) ^ u⁻¹) (∑ i, F.view LX (x i) ^ u⁻¹) := by
  obtain ⟨d,z,hd⟩ := quote_points F.dense
  let y n i j := d n (x i j)
  have yt i : Tendsto (fun n => σ ∘ y n i) atTop (𝓝 (x i)) :=
    tendsto_pi_nhds.mpr fun _ => hd _
  have con := (F.cont LX).rpow_const (fun _ => Or.inr (inv_pos.mpr hu).le)
  have left := (con.tendsto _).comp (tendsto_finsetSum Finset.univ fun i _ => yt i)
  have right := tendsto_finsetSum Finset.univ fun i _ => (con.tendsto _).comp (yt i)
  refine hc.mem_of_tendsto (left.prodMk_nhds right) (Eventually.of_forall fun n => ?_)
  dsimp only [Set.mem_ofPred,Function.comp_apply]
  rw [show ∑ i, σ ∘ y n i = σ ∘ ∑ i, y n i by ext; simp]
  simp only [F.agree]
  exact h _ (by intro i j e; simp [y,e,z])

lemma sum (hL : LX.supp ⊆ s) (x : I → X → ℂ) :
    F.view LX (∑ i, x i) ^ (width s + t)⁻¹ ≤ ∑ i, F.view LX (x i) ^ (width s + t)⁻¹ := by
  have hu := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg s) P.tpos
  exact F.sum_transfer x hu (· ≤ ·) (isClosed_le continuous_fst continuous_snd)
    fun y _ => LocalPrice.Plus.sum hu (F.reliable hu le_rfl hL) y

lemma direct (hv : v.Tight) (hp : P.Sharp)
    {x : I → X → ℂ} (hx : Profile.Block s LX x) (hs : s.Nonempty) (hL : LX.supp ⊆ s) :
    F.view LX (∑ i, x i) ^ (width s + t/2)⁻¹ = ∑ i, F.view LX (x i) ^ (width s + t/2)⁻¹ := by
  have hu := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg s) (half_pos P.tpos)
  exact F.sum_transfer x hu Eq (isClosed_eq continuous_fst continuous_snd)
    fun _ hy => P.direct hv F.reliable hp hs (fun a ha _ _ _ _ r h g =>
      hx a ha _ _ _ _ r (fun e => h (hy _ _ e)) (fun e => g (hy _ _ e))) hL

end Lens
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
