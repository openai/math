module
public import OAI.Yamabe.Dirac.SymbolAlgebra
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# Dirac: first-order laws and covariance
-/

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable
  {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]
  {rot : K →G (E ≃L[ℝ] E)}
  {ρ : K →G (S ≃L[ℝ] S)} {τ : K →G (T ≃L[ℝ] T)}
  {σ : E →L[ℝ] S →L[ℝ] T}
  {P : Bundle X K} {A : Connection X K} {θ : Solder X E} {s : Set X} {x : X}
variable {u v : X → S}

/-! ## Pointwise dependence -/

section
variable [RegularModel X 1]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] in
/-- Germ dependence even for bundle and set. -/
theorem operatorWithin_congr_germ {s' : Set X} {P' : Bundle X K} {θ' : Solder X E}
    {A' : Connection X K}
    (hx : x ∈ s) (hs : s =ᶠ[𝓝 x] s') (hP : P.frame x =ᶠ[𝓝[s] x] P'.frame x)
    (hθ : θ x = θ' x) (hA : A x = A' x) (hu : u =ᶠ[𝓝[s] x] v) :
    operatorWithin σ θ ρ P A u s x = operatorWithin σ θ' ρ P' A' v s' x := by
  simp only [operatorWithin]
  rw [hθ, ← Bundle.covariantDerivativeWithin_congr_set hs]
  apply congrArg
  simp only [Bundle.covariantDerivativeWithin, Connection.push, hA, hu.eq_of_nhdsWithin hx]
  congr 1
  apply diffWithin_congr hx
  filter_upwards [hP, hu] with y hPy huy
  change (ρ (P.frame x y)).symm (u y) = (ρ (P'.frame x y)).symm (v y)
  rw [hPy,huy]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] in
theorem operatorWithin_congr (hx : x ∈ s) (hu : u =ᶠ[𝓝[s] x] v) :
    operatorWithin σ θ ρ P A u s x = operatorWithin σ θ ρ P A v s x := by
  exact operatorWithin_congr_germ hx .rfl .rfl rfl rfl hu

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] in
/-- Shrink domain of differentiation. Need x in both sets?
Here x ∈ r and s ∈ 𝓝[r] x guarantees x ∈ s. -/
theorem operatorWithin_mono {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r)
    (hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hv : (P.push ρ).SmoothSectionWithin 1 v s x) :
    operatorWithin σ θ ρ P A v r x = operatorWithin σ θ ρ P A v s x := by
  simp only [operatorWithin]
  rw [Bundle.covariantDerivativeWithin_mono_of_mem_nhdsWithin hv hx hr hs hrs]

/-! ## Linearity and Leibniz -/

omit [RegularModel X 1] [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] in
theorem operatorWithin_zero : operatorWithin σ θ ρ P A 0 s = 0 := by
  funext x
  simp only [operatorWithin, Bundle.covariantDerivativeWithin_zero, Pi.zero_apply, map_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] in
theorem operatorWithin_add (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hu : (P.push ρ).SmoothSectionWithin 1 u s x) (hv : (P.push ρ).SmoothSectionWithin 1 v s x) :
    operatorWithin σ θ ρ P A (u+v) s x =
      operatorWithin σ θ ρ P A u s x + operatorWithin σ θ ρ P A v s x := by
  simp only [operatorWithin]
  rw [Bundle.covariantDerivativeWithin_add hx hs hu hv, map_add]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] in
theorem operatorWithin_sub (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hu : (P.push ρ).SmoothSectionWithin 1 u s x) (hv : (P.push ρ).SmoothSectionWithin 1 v s x) :
    operatorWithin σ θ ρ P A (u-v) s x =
      operatorWithin σ θ ρ P A u s x - operatorWithin σ θ ρ P A v s x := by
  simp only [operatorWithin]
  rw [Bundle.covariantDerivativeWithin_sub hx hs hu hv, map_sub]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] [RegularModel X 1] in
theorem operatorWithin_neg (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    operatorWithin σ θ ρ P A (-v) s x = -operatorWithin σ θ ρ P A v s x := by
  simp only [operatorWithin]
  rw [Bundle.covariantDerivativeWithin_neg hx hs, map_neg]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] in
theorem operatorWithin_sum {ι : Type} {t : Finset ι} {w : ι → X → S}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hw : ∀ i ∈ t, (P.push ρ).SmoothSectionWithin 1 (w i) s x) :
    operatorWithin σ θ ρ P A (∑ i ∈ t, w i) s x =
      ∑ i ∈ t, operatorWithin σ θ ρ P A (w i) s x := by
  simp only [operatorWithin]
  rw [Bundle.covariantDerivativeWithin_sum hx hs hw, map_sum]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] [RegularModel X 1] in
theorem operatorWithin_const_smul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (c : ℝ) :
    operatorWithin σ θ ρ P A (c • v) s x = c • operatorWithin σ θ ρ P A v s x := by
  simp only [operatorWithin]
  rw [Bundle.covariantDerivativeWithin_const_smul hx hs c, map_smul]

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] in
theorem operatorWithin_smul {f : X → ℝ} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1)
    (hf : SmoothWithin 1 f s x) (hv : (P.push ρ).SmoothSectionWithin 1 v s x) :
    operatorWithin σ θ ρ P A (f • v) s x =
      f x • operatorWithin σ θ ρ P A v s x + principalSymbol σ θ x (diffWithin f s x) (v x) := by
  have hfr : (P.push ρ).frame x x = 1 := by rw [Bundle.frame_push, hP, map_one]
  rw [show f • v = fun y ↦ f y • v y from rfl]
  simp only [operatorWithin]
  rw [Bundle.covariantDerivativeWithin_smul hx hs hfr hf hv, map_add, map_smul, contract_smulRight]

/-! ## Covariance -/

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] in
/-- Gauge action, forward. -/
theorem EquivariantSymbol.operatorWithin_gaugeW (he : EquivariantSymbol rot ρ τ σ)
    {Q : Bundle X K} {g : X → K} {θ' : Solder X E}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (hg : P.SmoothBundleMapWithin Q 1 g s x)
    (hθ : θ' x = (rot (g x)).toContinuousLinearMap ∘L θ x)
    (hv : (P.push ρ).SmoothSectionWithin 1 v s x) :
    operatorWithin σ θ' ρ Q (P.gaugeWithin Q g A s) (fun y ↦ ρ (g y) (v y)) s x =
      τ (g x) (operatorWithin σ θ ρ P A v s x) := by
  have hp : (P.push ρ).frame x x = 1 := by rw [Bundle.frame_push, hP, map_one]
  have hq : (Q.push ρ).frame x x = 1 := by rw [Bundle.frame_push, hQ, map_one]
  simp only [operatorWithin, hθ]
  have hB := (Bundle.gaugeWithin_push ρ hx hs hg A).symm
  rw [Bundle.covariantDerivativeWithin_congr hx hB .rfl]
  have hg' : (P.push ρ).SmoothBundleMapWithin (Q.push ρ) 1 (ρ ∘ g) s x := hg.push ρ
  rw [show (fun y => ρ (g y) (v y)) = (fun y => (ρ ∘ g) y (v y)) from rfl,
    Bundle.covariantDerivativeWithin_gaugeWithin hx hs hp hq hg' hv]
  exact he.contract_map _ _ _

variable
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {Y : Type} [TopologicalSpace Y] [Space Y] [Model Y G]
  [RegularModel Y 1] {f : Y → X} {t : Set Y} {y : Y}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [FiniteDimensional ℝ F] [FiniteDimensional ℝ
    G] in
/-- Pullback (including slices with parameter leaves). -/
theorem operatorWithin_pullW (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f t y) (hm : ∀ᶠ z in 𝓝[t] y, f z ∈ s)
    (hi : (diffWithin f t y).IsInvertible)
    (hv : (P.push ρ).SmoothSectionWithin 1 v s (f y)) :
    operatorWithin σ (Solder.pullWithin f t θ) ρ (P.pull f) (Connection.pullWithin f t A) (v ∘ f) t y =
      operatorWithin σ θ ρ P A v s (f y) := by
  simp only [operatorWithin]
  rw [show (P.pull f).push ρ = (P.push ρ).pull f from rfl,
    ← Connection.pullWithin_push, Bundle.covariantDerivativeWithin_pullWithin' hy ht hs hf hm hv]
  exact contract_precomp σ hi _ _

end

/-! ## Regularity -/

variable {n : ℕ∞}

omit [Model X F] [LieGroup K] [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
/-- Smooth contraction. The source bundle R need not be tangent, and
`X` needs no model assumptions for this construction. -/
theorem EquivariantSymbol.vw_contract (he : EquivariantSymbol rot ρ τ σ)
    {R : VectorBundle X F} {θ : X → F →L[ℝ] E}
    (hθ : (R.hom (P.push rot)).SmoothSectionWithin n θ s x) (hi : (θ x).IsInvertible) :
    ((R.hom (P.push ρ)).hom (P.push τ)).SmoothSectionWithin n (fun y ↦ contract σ (θ y)) s x := by
  have hc : (((P.push rot).hom (P.push ρ)).hom (P.push τ)).SmoothSectionWithin n (fun _ ↦ contractSymbol σ) s x := by
    apply Bundle.smoothSectionWithin_intertwiner
    intro y a
    rw [Bundle.frame_hom, Bundle.frame_push, Bundle.frame_push, Bundle.frame_push]
    apply he.contractSymbol_map
    intro e
    simp
  have ht := (Bundle.smoothSection_compL (P.push rot) R (P.push ρ) (n := n)).smoothSectionWithin
    (s := s) (x := x)
  unfold contract
  exact hc.clm_comp (ht.clm_flip.clm_apply (hθ.clm_inverse hi))

variable [RegularModel X ⊤]

omit [FiniteDimensional ℝ T] in
theorem EquivariantSymbol.vw_operatorWithin (he : EquivariantSymbol rot ρ τ σ)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin (n+1) s x)
    (hθ : Solder.RegularWithin (P.push rot) n θ s x)
    (hA : P.SmoothConnectionWithin n A s x)
    (hv : (P.push ρ).SmoothSectionWithin (n+1) v s x) :
    (P.push τ).SmoothSectionWithin n (operatorWithin σ θ ρ P A v s) s x := by
  have hc := EquivariantSymbol.vw_contract he hθ.1
    (hθ.2.self_of_nhdsWithin (mem_insert _ _))
  have ha := hA.push ρ hx hs (hP.of_le (le_add_self))
  exact hc.clm_apply (ha.covariantDerivativeWithin hx hs (hP.push ρ) hv)

/-! ## Infinitesimal equivariance -/

theorem EquivariantSymbol.dLie (he : EquivariantSymbol rot ρ τ σ) (z : Lie K) (e : E) (w : S) :
    τ.dLie z (σ e w) = σ (rot.dLie z e) w + σ e (ρ.dLie z w) := by
  exact SmoothGroupHom.dLie_link₂ rot ρ τ σ he.equiv z e w

end Yamabe.Dirac

end
end
end OAI
