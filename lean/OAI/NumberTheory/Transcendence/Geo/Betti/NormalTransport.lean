module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Normal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Transport of complex orientation along a transverse disk

Suppose two sets of complex normal coordinates are given at x. Evaluate
the second on a holomorphic section through x of the first. We show

* the derivative is invertible (also in the presence of singularities of
  the ambient or the support);
* hence pulling back any cohomology class with support in the origin via
  the two maps gives the same result, on a sufficiently small disk in the
  normal space.
-/

@[expose] public section
noncomputable section

open Set Function Filter Topology
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Set X} {T : Set Y} {i : ℤ} {R : Type} [Ring R]

/-- Invariance across a parameter space, as in the argument of
`Lefschetz.Support` for interval homotopies. -/
lemma subPull_family {P : Type} [TopologicalSpace P] [ContractibleSpace P]
    (F : C(P × X, Y)) (p q : P) (f g : C(X, Y))
    (f₀ : ∀ x, F (p, x) = f x) (g₁ : ∀ x, F (q, x) = g x)
    (hF : MapsTo F (Prod.snd ⁻¹' S) T) (hf : MapsTo f S T) (hg : MapsTo g S T)
    (y : subH R T i) :
    subPull R f hf i y = subPull R g hg i y := by
  let j (p : P) := (ContinuousMap.const X p).prodMk (.id X)
  have hj (p) : MapsTo (j p) S (Prod.snd ⁻¹' S) := fun _ hx => hx
  obtain rfl : f = F.comp (j p) := (ContinuousMap.ext f₀).symm
  obtain rfl : g = F.comp (j q) := (ContinuousMap.ext g₁).symm
  obtain ⟨x,h⟩ := (subPull_bijective_triv R .snd (Homeomorph.prodComm P X)
    (fun _ => rfl) S i).2 (subPull R F hF i y)
  rw [← subPull_comp_apply _ _ (hj p) _ hF, ← subPull_comp_apply _ _ (hj q) _ hF,
    ← h]
  erw [subPull_comp_apply,subPull_comp_apply]
  rfl

variable {r : ℕ}
local notation "V" => Cn r

namespace NormalTransport

lemma intervalContractible : ContractibleSpace I :=
  (convex_Icc _ _).contractibleSpace ⟨_,(0 : I).property⟩

open Module.End in
lemma pencil (L : V →L[ℂ] V) (hL : Injective L) :
    ∃ p : Path (0 : ℂ) 1, ∀ t v, v ≠ 0 → v - p t • (v - L v) ≠ 0 := by
  let N := LinearMap.id - L.toLinearMap
  let B : Set ℂ := {z | ∃ v, v ≠ 0 ∧ v - z • (v - L v) = 0}
  have h0 : (0 : ℂ) ∈ Bᶜ := by simp [B]
  have h1 : (1 : ℂ) ∈ Bᶜ := by simp [B,(map_eq_zero_iff L hL)]
  have fin : B.Finite := by
    refine (finite_hasEigenvalue N |>.image Inv.inv).subset ?_
    intro z hz
    have nz : z ≠ 0 := by rintro rfl; exact h0 hz
    obtain ⟨v,hv,e⟩ := hz
    refine ⟨z⁻¹,hasEigenvalue_of_hasEigenvector (hasEigenvector_iff.mpr ⟨?_,hv⟩),inv_inv _⟩
    rw [mem_eigenspace_iff, eq_inv_smul_iff₀ nz]
    exact (sub_eq_zero.mp e).symm
  obtain ⟨p,hp⟩ := (fin.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).joinedIn 0 h0 1 h1
  exact ⟨p,fun t v hv e => hp t ⟨v,hv,e⟩⟩

lemma linear_pull (L : V →L[ℂ] V) (hL : Injective L) (g : C(X, V))
    (hg : MapsTo g S {0}ᶜ) (hlg : MapsTo (L ∘ g) S {0}ᶜ)
    (v : subH R ({0}ᶜ : Set V) i) :
    subPull R g hg i v =
      subPull R ((⟨_,L.continuous⟩ : C(V,V)).comp g) hlg i v := by
  obtain ⟨p,hp⟩ := pencil L hL
  have := intervalContractible
  exact subPull_family
    ⟨fun z => g z.2 - p z.1 • (g z.2 - L (g z.2)),by fun_prop⟩
    0 1 _ _ (fun x => by simp) (fun x => by simp) (fun z h => hp _ _ (hg h)) _ _ v

lemma near_nz {L M : V →L[ℂ] V} (h : LeftInverse M L) {f : V → V} (hz : f 0 = 0)
    (hf : HasFDerivAt f L 0) :
    ∀ᶠ x in 𝓝 (0 : V), x ≠ 0 → ∀ t : I, L x + ((t : ℝ) : ℂ) • (f x - L x) ≠ 0 := by
  filter_upwards [(M.hasFDerivAt.comp 0 hf).isLittleO.bound (show 0 < (1/2 : ℝ) by norm_num)]
    with x hx
  simp only [comp_apply,hz,map_zero,sub_zero,ContinuousLinearMap.comp_apply,h x] at hx
  intro nz t e
  apply_fun M at e
  rw [map_add,map_smulₛₗ,map_sub,h x,map_zero,add_eq_zero_iff_neg_eq] at e
  apply_fun norm at e
  rw [norm_neg,norm_smul,RingHom.id_apply,Complex.norm_real,Real.norm_of_nonneg t.property.1] at e
  linarith [mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg (M (f x) - x)),
    norm_pos_iff.mpr nz]

/-- Local transport. The derivative is for an extension agreeing on D. -/
lemma subPull_of_deriv {D : Set V}
    {f : V → V} {L M : V →L[ℂ] V} (h : LeftInverse M L)
    (hz : f 0 = 0) (hf : HasFDerivAt f L 0)
    (F : C(D, V)) (eq : ∀ x, F x = f x)
    (hF : MapsTo F (subVal D ⁻¹' {0}ᶜ) {0}ᶜ) (v : subH R ({0}ᶜ : Set V) i) :
    subPull R (subVal D) (mapsTo_preimage _ _) i v = subPull R F hF i v := by
  obtain ⟨U,hu,ou,u₀⟩ := mem_nhds_iff.mp (near_nz h hz hf)
  let W := subVal D ⁻¹' U
  have n : NearSupp (subVal D ⁻¹' {0}ᶜ) (subVal W) :=
    .of_subset (isOpen_compl_singleton.preimage (subVal D).continuous)
      (ou.preimage (subVal D).continuous)
      (fun x hx => show x.1 ∈ U from (show x.1 = 0 from not_not.mp hx).symm ▸ u₀)
  let J : C(D,V) := ⟨_,L.continuous.comp (subVal D).continuous⟩
  have hj : MapsTo J (subVal D ⁻¹' {0}ᶜ) {0}ᶜ :=
    fun _ hx => (map_ne_zero_iff _ h.injective).mpr hx
  refine (linear_pull L h.injective _ (mapsTo_preimage _ _) hj v).trans ?_
  change subPull R J hj i v = _
  apply (n.bijective R i).1
  rw [subPull_comp_apply,subPull_comp_apply]
  have := intervalContractible
  refine subPull_family (P := I)
    ⟨fun z => J (subVal W z.2) + ((z.1 : ℝ) : ℂ) •
      (F (subVal W z.2) - J (subVal W z.2)),by fun_prop⟩
    (0 : I) 1 _ _ (fun _ => by simp) (fun _ => by simp) ?_ _ _ v
  rintro ⟨t,x⟩ hx
  change L x.val.val + _ • (F x.val - _) ≠ 0
  rw [eq]
  exact hu x.2 hx t

/-- A left inverse to the derivative, by subtraction in the joint differential. -/
lemma deriv_aux {g : V → V} {k : V × V → V}
    (hg : DifferentiableAt ℂ g 0) (hk : DifferentiableAt ℂ k (0,0))
    (g0 : g 0 = 0)
    (hz : ∀ᶠ t in 𝓝 (0 : V), k (0,t) = 0)
    (hi : ∀ᶠ t in 𝓝 (0 : V), k (g t,t) = t) :
    ∃ M : V →L[ℂ] V, LeftInverse M (fderiv ℂ g 0) := by
  let K := fderiv ℂ k (0,0)
  refine ⟨K.comp (ContinuousLinearMap.inl ℂ _ _),fun v => ?_⟩
  have ez := hk.hasFDerivAt.comp 0
    ((hasFDerivAt_const (0 : V) (0 : V)).prodMk (hasFDerivAt_id _))
  have dk : HasFDerivAt k K (g 0,0) := by rw [g0]; exact hk.hasFDerivAt
  have ei := dk.comp (f := fun x => (g x,x)) 0 (hg.hasFDerivAt.prodMk (hasFDerivAt_id _))
  have w : K (0,v) = 0 := DFunLike.congr_fun (ez.unique
    ((hasFDerivAt_const _ _).congr_of_eventuallyEq hz)) v
  have y : K (fderiv ℂ g 0 v,v) = v := DFunLike.congr_fun (ei.unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq hi)) v
  change K (fderiv ℂ g 0 v,0) = v
  simpa using (show K ((fderiv ℂ g 0 v,v) - (0,v)) = v by rw [map_sub,y,w,sub_zero])

variable [Plots X] {z w : X → Cn r}

/-- Transition derivative on a normal slice has a left inverse. -/
lemma deriv_slice {a : V → X} (ha : HolAt a 0) (h0 : a 0 ∈ S)
    (hz : NormalCoord S (a 0) z) (hw : NormalCoord S (a 0) w)
    (e : z ∘ a =ᶠ[𝓝 0] id) :
    ∃ M : V →L[ℂ] V, LeftInverse M (fderiv ℂ (w ∘ a) 0) := by
  obtain ⟨B,_,_,p,hp⟩ := hw.iso
  have pa := hp.holAt.snd.comp ha
  have w0 := hw.zero h0
  obtain ⟨b,hb,l,t⟩ := hp.exists_inverse
  have b0 : b (w (a 0),p (a 0)) = a 0 := l.self_of_nhds
  change HolAt b (w (a 0),p (a 0)) at hb
  rw [w0] at b0 hb
  change _ =ᶠ[𝓝 (w (a 0),p (a 0))] _ at t
  rw [w0] at t
  have zb : HolAt (z ∘ b) (0,p (a 0)) := (b0.symm ▸ hz.holAt : HolAt z _).comp hb
  let c (v : V × V) := (v.1,p (a v.2))
  have hk : HolAt ((z ∘ b) ∘ c) (0,0) :=
    zb.comp (f := c) (regAt_fst.prodMk (pa.comp (f := Prod.snd) (x := (0,0)) regAt_snd))
  apply deriv_aux ((hw.holAt.comp ha).analyticAt.differentiableAt)
    hk.analyticAt.differentiableAt w0
  · have ct : Tendsto (fun v => ((0 : V),p (a v))) (𝓝 0) (𝓝 ((0 : V),p (a 0))) :=
      tendsto_const_nhds.prodMk_nhds pa.continuousAt
    have bt := hb.continuousAt.tendsto
    rw [b0] at bt
    filter_upwards [ct.eventually t,
      (bt.comp ct).eventually hz.equations, (bt.comp ct).eventually hw.equations]
      with _ r zh wh
    exact zh.mp (wh.mpr (Prod.ext_iff.mp r).1)
  · filter_upwards [ha.continuousAt.eventually l,e] with _ eq ez
    exact (congrArg z eq).trans ez

lemma subPull_slice {a : V → X} (ha : HolAt a 0) (h0 : a 0 ∈ S)
    (hz : NormalCoord S (a 0) z) (hw : NormalCoord S (a 0) w)
    (e : z ∘ a =ᶠ[𝓝 0] id)
    {D : Set V} (F : C(D, V)) (eq : ∀ v, F v = w (a v))
    (hF : MapsTo F (subVal D ⁻¹' {0}ᶜ) {0}ᶜ) (v : subH R ({0}ᶜ : Set V) i) :
    subPull R (subVal D) (mapsTo_preimage _ _) i v = subPull R F hF i v :=
  let ⟨_,l⟩ := deriv_slice ha h0 hz hw e
  subPull_of_deriv l (hw.zero h0)
    (hw.holAt.comp ha).analyticAt.differentiableAt.hasFDerivAt F eq hF v

end NormalTransport

end OAI.NumberTheory.Transcendence.Betti
