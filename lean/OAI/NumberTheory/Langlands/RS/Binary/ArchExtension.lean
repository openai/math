module

public import OAI.NumberTheory.Langlands.Targets
public import OAI.NumberTheory.Langlands.RS.Binary.Seed
public import OAI.NumberTheory.Langlands.BuildPackets
import OAI.NumberTheory.Langlands.SmoothTensorSwap
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.FlathSmooth
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.TensorRep
import OAI.Analysis.Langlands.HilbRepGram
import OAI.LieTheory.Langlands.Ops
import Mathlib.Analysis.Calculus.ContDiff.Basic
import OAI.NumberTheory.Langlands.Place.WithInfinite

/-!
# Interpolating two automorphic packets

If each packet has uniform archimedean extension to the smooth tensor product
for fixed finite inputs, the pair admits a uniformly bounded evaluation pairing
on the canonical targets. This is the global functional-analytic step in the
construction of binary seeds.
-/

public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.RS.Binary

private lemma uniform {M S : Type} [AddCommGroup S] [Module ℂ S]
    [UniformSpace S] [IsUniformAddGroup S] [ContinuousSMul ℂ S]
    [BarrelledSpace ℂ S] (T : M → S →L[ℂ] ℂ)
    (h : ∀ x, BddAbove (Set.range fun m => ‖T m x‖)) (x) :
    ∃ C : ℝ, ∀ᶠ x' in 𝓝 x, ∀ m, ‖T m x'‖ ≤ C := by
  have he := ((norm_withSeminorms ℂ ℂ).banach_steinhaus (𝓕 := T)
    (fun _ x => h x)).equicontinuous
  obtain ⟨C,hC⟩ := h x
  refine ⟨C+1, ?_⟩
  filter_upwards [he x _ (Metric.dist_mem_uniformity (show (0:ℝ) < 1 by norm_num))] with y hy m
  calc
    _ ≤ ‖T m x‖ + dist (T m x) (T m y) := by
      simpa using dist_triangle (0:ℂ) (T m x) (T m y)
    _ ≤ C + 1 := add_le_add (hC ⟨m,rfl⟩) (le_of_lt (hy m))

open HilbRep Function

section

variable {ι κ M : Type} [Finite ι] [Finite κ]
    {G : ι → κ → Type} [∀ i j, Group (G i j)] [∀ i j, TopologicalSpace (G i j)]
    [∀ i j, IsMatrixLie (G i j)] (π : ∀ i j, HilbRep (G i j))

private lemma swap_family (T : ∀ j, M → (tensor (π · j)).Smooth →L[ℂ] ℂ)
    (h : ∀ j x, BddAbove (Set.range fun m => ‖T j m x‖)) :
    ∃ g : M → ContinuousMultilinearMap ℂ (fun i => (tensor (π i)).Smooth) ℂ,
      (∀ y, ∃ C : ℝ, ∀ᶠ y' in 𝓝 y, ∀ m, ‖g m y'‖ ≤ C) ∧
      ∀ m (x : ∀ i j, (π i j).Smooth),
        g m (fun i => smoothTensorPure (π i) (x i)) =
          ∏ᶠ j, T j m (smoothTensorPure (π · j) (x · j)) := by
  obtain ⟨S,hS⟩ := exists_swap_smoothTensor π
  obtain ⟨L,hL,he⟩ := exists_bounded_smoothTensorScalar _ T h
  let R := smoothTensorPureCLM (fun i => tensor (π i))
  refine ⟨fun m => ((L m).comp S).compContinuousMultilinearMap R, ?_, ?_⟩
  · intro y
    obtain ⟨C,hC⟩ := uniform L hL (S (R y))
    exact ⟨C, ((S.continuous.comp R.cont).tendsto y).eventually hC⟩
  · intro m x
    exact (congrArg (L m) (hS x)).trans (he m _)

end

variable {a b : ℕ} {F : Type} [Field F] [NumberField F]

noncomputable section

abbrev archReps (π : AutoFamily F a) (i : NumberField.InfinitePlace F) :=
  (π (.infinite i)).rep

variable {π : AutoFamily F a} {σ : AutoFamily F b}
    {r : Realization π.toFamily} {s : Realization σ.toFamily}
    {u₀ : π.toFamily.Vec} {w₀ : σ.toFamily.Vec}

/-- Bounded arch extension, with finite slots fixed. -/
@[expose]
def Extends (r : Realization π.toFamily) (u₀ : π.toFamily.Vec) : Prop :=
  ∀ x : FinTuple (fun v => (π.toFamily v).V), (∀ᶠ v in cofinite, x v = finPart u₀ v) →
    ∃ L : MGL a (Adele F) → (tensor (archReps π)).Smooth →L[ℂ] ℂ,
      (∀ z, BddAbove (Set.range fun m => ‖L m z‖)) ∧
      ∀ m y, L m (smoothTensorPure (archReps π) y) = r (gather x y) m

private abbrev Inputs (π : AutoFamily F a) (σ : AutoFamily F b) (v : Place F) :=
  (π.toFamily v).V × (σ.toFamily v).V

private abbrev M (a b : ℕ) (F : Type) [Field F] [NumberField F] :=
  MGL a (Adele F) × MGL b (Adele F)

private def seed (r : Realization π.toFamily) (s : Realization σ.toFamily)
    (m : M a b F) (x : ∀ v, Inputs π σ v) :=
  r (fun v => (x v).1) m.1 * s (fun v => (x v).2) m.2

private abbrev join (π : AutoFamily F a) (σ : AutoFamily F b) (v) :=
  uncurry (standardTargets π σ v).join

private lemma arch_seed (hr : Extends r u₀) (hs : Extends s w₀)
    (x : FinTuple (Inputs π σ))
    (hx : ∀ᶠ v in cofinite, x v = (finPart u₀ v, finPart w₀ v)) :
    ∃ g : M a b F → ArchTuple (fun v => (standardTargets π σ v).Vectors) → ℂ,
      ArchFamily g ∧ ∀ m y, g m (fun v => join π σ _ (y v)) = seed r s m (gather x y) := by
  obtain ⟨L,hL,eL⟩ := hr (fun v => (x v).1) (hx.mono fun _ => congrArg Prod.fst)
  obtain ⟨R,hR,eR⟩ := hs (fun v => (x v).2) (hx.mono fun _ => congrArg Prod.snd)
  let A i := archPair (archReps π i) (archReps σ i)
  let T : ∀ j : Bool, M a b F → (tensor (A · j)).Smooth →L[ℂ] ℂ :=
    bin (fun m => L m.1) (fun m => R m.2)
  have h (j) (z) : BddAbove (Set.range fun m => ‖T j m z‖) := by
    cases j
    · exact (hL z).mono (by rintro _ ⟨m,rfl⟩; exact ⟨m.1,rfl⟩)
    · exact (hR z).mono (by rintro _ ⟨m,rfl⟩; exact ⟨m.2,rfl⟩)
  obtain ⟨g,hg,eg⟩ := swap_family A T h
  refine ⟨fun m y => g m y, ⟨?_, fun m => (g m).cont, hg⟩, ?_⟩
  · intro _ m v z
    exact ⟨(g m).toMultilinearMap.toLinearMap z v, fun _ => rfl⟩
  · intro m y
    let y' (i) : ∀ j, (A i j).Smooth := bin (y i).1 (y i).2
    refine (eg m y').trans ?_
    rw [finprod_eq_prod_of_fintype, Fintype.prod_bool, mul_comm]
    change L _ (smoothTensorPure _ (fun i => (y i).1)) *
      R _ (smoothTensorPure _ (fun i => (y i).2)) = _
    rw [eL, eR]
    unfold seed
    congr 2 <;> funext v <;> cases v <;> rfl

private def slot [DecidableEq (Place F)] {P : Family a F}
    (r : Realization P) (g : MGL a (Adele F)) (u : P.Vec) (v) : (P v).V →ₗ[ℂ] ℂ where
  toFun y := r (update u v y) g
  map_add' _ _ := r.add ..
  map_smul' _ _ := r.smul ..

private lemma finite_seed [DecidableEq (Place F)] (r : Realization π.toFamily)
    (s : Realization σ.toFamily) (m) (v) (x) :
    ∃ L : (standardTargets π σ (.finite v)).Vectors →ₗ[ℂ] ℂ,
      ∀ y, seed r s m (update x (.finite v) y) = L (join π σ _ y) := by
  let l := slot r m.1 (fun v => (x v).1) (.finite v)
  let k := slot s m.2 (fun v => (x v).2) (.finite v)
  refine ⟨TensorProduct.lift (l.smulRight k), fun y => ?_⟩
  refine Eq.trans ?_ (TensorProduct.lift.tmul (f' := l.smulRight k) y.1 y.2).symm
  unfold seed
  change _ = r (update _ (.finite v) y.1) _ * s (update _ (.finite v) y.2) _
  congr 2 <;> funext w <;> by_cases h : w = .finite v
    <;> first | (subst w; simp) | rw [update_of_ne h, update_of_ne h]

theorem pairing_of_extends
    (hr : Extends r u₀) (hs : Extends s w₀)
    (hu : π.toFamily.IsVacuum u₀) (hw : σ.toFamily.IsVacuum w₀) :
    Nonempty (Pairing (standardTargets π σ) r s u₀ w₀) := by
  classical
  obtain ⟨J,hJ,eJ⟩ := interpolate (join π σ) (fun v => (u₀ v, w₀ v))
    (fun _ => algTarget_span _ _) (seed r s) (finite_seed r s) (arch_seed hr hs)
  refine ⟨⟨total_standardTargets .., hu, hw, J, hJ, ?_⟩⟩
  intro g h u w ha hb
  refine eJ (g,h) (fun v => (u v, w v)) ?_
  exact (ha.and hb).mono (fun _ hv => Prod.ext hv.1 hv.2)

end
end OAI.NumberTheory.Langlands.RS.Binary
end

/-!
# Archimedean extension for automorphic packets

With finite inputs fixed, Flath's Gram equality extends the pure tensor map
continuously in the archimedean tensor product. On smooth vectors it maps
into the global smooth vectors at fixed finite level. This yields the joint
extension required in binary interpolation.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands.RS.Binary

open Analysis.Langlands LieTheory.Langlands

private lemma gram {ι E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (c : ℝ) (f : ι → E) (g : ι → F)
    (hf : Dense (Submodule.span ℂ (Set.range f) : Set E))
    (h : ∀ i j, ⟪g i, g j⟫_ℂ = (c : ℂ)^2 * ⟪f i, f j⟫_ℂ) :
    ∃ L : E →L[ℂ] F, ∀ i, L (f i) = g i := by
  by_cases hc : c = 0
  · refine ⟨0, fun i => ?_⟩
    exact (inner_self_eq_zero.mp (show ⟪g i, g i⟫_ℂ = 0 by rw [h,hc]; simp)).symm
  have h' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨T, hT⟩ := extend_gram f (fun i => (c : ℂ)⁻¹ • g i) hf (fun i j => by
    rw [inner_smul_left, inner_smul_right, h, map_inv₀, Complex.conj_ofReal]
    field_simp)
  refine ⟨(c : ℂ) • T.toContinuousLinearMap, fun i => ?_⟩
  change (c : ℂ) • T (f i) = _
  rw [hT, smul_inv_smul₀ (by exact_mod_cast hc : (c : ℂ) ≠ 0)]

open HilbRep MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
    {π : HilbDual (MGL n (Adele F))} (d : FlathData π)

private lemma hilbert_lift (x : π.loc.Vectors) (hx : d.Good x) :
    ∃ L : tensor (archReps π.loc) →L[ℂ] π.rep, ∀ y,
      L (tensorPure _ y) = d.pure (gather (finPart x) y) := by
  classical
  let S := (eventually_cofinite.mp (Place.eventually_iff_finite.mp hx)).toFinset
  have ht (y) : ∀ v ∉ Place.withInfinite S, gather (finPart x) y v = d.base v := by
    rintro (v|v)
    · simp [S, gather, finPart]
    · simp
  apply gram (∏ v ∈ S, ‖x (.finite v)‖) _ _ (dense_tensorPure _)
  intro i j
  rw [inner_tensorPure, d.inner_pure_of_tail _ (ht i) (ht j), Place.prod_withInfinite,
    Complex.ofReal_prod, ← Finset.prod_pow]
  simp only [gather, finPart, inner_self_eq_norm_sq_to_K]
  rfl


private lemma smooth_lift {x} (hx : d.Good (π.loc.values x)) :
    ∃ L : (tensor (archReps π.loc)).Smooth →L[ℂ] π.rep.ASmooth, ∀ y,
      L (smoothTensorPure _ y) = d.vector (gather (finPart x) y) := by
  let A := π.loc.toFamily
  let T := tensor (archReps π.loc)
  obtain ⟨B,hB⟩ := hilbert_lift d _ hx
  have ha (g : ArchGL n F) : (π.rep.arch.ρ g).comp B = B.comp (T.ρ g) := by
    refine ContinuousLinearMap.ext_on (dense_tensorPure _) ?_
    rintro _ ⟨y, rfl⟩
    change π.rep.ρ (ofArch g) (B (tensorPure _ y)) =
      B ((tensor _).ρ g (tensorPure _ y))
    rw [ρ_tensorPure, hB, hB, d.ρ_pure]
    apply congrArg d.pure
    funext v
    cases v with
    | infinite => rfl
    | finite v => exact (π.loc _).rep.ρ_one _
  have hf : ∀ᶠ k : FinGL n F in 𝓝 1, (π.rep.ρ k).comp B = B := by
    have hv := π.loc.continuousAct.varies (d.vacuum hx) (.refl x)
      (X := fun _ => x) ⟨fun _ => tendsto_const_nhds, .of_forall fun _ => rfl⟩
      (continuous_subtype_val.tendsto (1 : FinGL n F))
    have hx' : ∀ᶠ k : FinGL n F in 𝓝 1, finPart (A.act k x) = finPart x := by
      rw [show (1 : FinGL n F).val = 1 from rfl, Family.act_one] at hv
      exact hv.fixed
    filter_upwards [hx'] with k hk
    refine ContinuousLinearMap.ext_on (dense_tensorPure _) ?_
    rintro _ ⟨y, rfl⟩
    rw [ContinuousLinearMap.comp_apply, hB, d.ρ_pure]
    apply congrArg d.pure
    funext v
    cases v with
    | infinite v => rw [mem_finGL.mp k.property v, ρ_one]
    | finite v =>
      exact (π.loc.fiberVal_act _ _ _).symm.trans
        (congrArg (π.loc.fiberVal _) (congrFun hk v))
  obtain ⟨L,hL⟩ := π.rep.exists_aSmooth_lift (B.comp T.sVal) (fun y => by
    have hs : LieTheory.Langlands.Smooth (fun g => π.rep.arch.ρ g (B y.val)) := by
      rw [show (fun g => π.rep.arch.ρ g (B y.val)) =
          (fun g => B (T.ρ g y.val)) from funext fun g => DFunLike.congr_fun (ha g) _]
      exact IsC.postcomp y.property (B.restrictScalars ℝ).contDiff
    refine ⟨⟨⟨_, hs⟩, π.rep.mem_aSub.mpr ?_⟩, rfl⟩
    exact hf.mono fun k hk => DFunLike.congr_fun hk _)
  refine ⟨L, fun y => π.rep.aVal_injective ?_⟩
  rw [hL, d.val_vector]
  refine (hB (fun i => (y i).val)).trans (congrArg d.pure ?_)
  exact funext fun | .finite _ => rfl | .infinite _ => rfl

variable [LevelRegular F] [NeZero n]

private lemma scalar_family (r : AutoRealization π.rep) {S : Type} [AddCommGroup S]
    [Module ℂ S] [UniformSpace S] [IsUniformAddGroup S] [ContinuousSMul ℂ S] [BaireSpace S]
    (L : S →L[ℂ] π.rep.ASmooth) (m) :
    ∃ B : S →L[ℂ] ℂ, ∀ y, B y = r.form (L y) m := by
  let b : S →ₗ[ℂ] ℂ :=
    (LinearMap.proj m).comp (r.form.comp L.toLinearMap)
  suffices Continuous b from ⟨⟨b,this⟩, fun _ => rfl⟩
  obtain ⟨k,hk,h⟩ := π.rep.exists_aLevel_forall_mem L
    (fun y => LevelRegular.levels π _)
  have hc : Continuous (fun y => (⟨L y, h y⟩ : π.rep.aLevel k)) :=
    L.continuous.subtype_mk _
  have hh := (LevelRegular.continuous (π := π) r hk).comp (hc.prodMk (continuous_const (y := m)))
  exact hh

theorem packet_extends (r : AutoRealization π.rep)
    (hb : ∀ t, BddAbove (Set.range fun g => ‖r.form t g‖))
    {x} (hx : d.Good (π.loc.values x)) :
    Extends (d.packet r).toRealization x := by
  intro y hy
  let u := gather y (archPart x)
  have hu : d.Good (π.loc.values u) := Place.eventually_iff_finite.mpr
    ((hy.and (Place.eventually_iff_finite.mp hx)).mono
      (fun v ⟨hv,he⟩ => (congrArg (π.loc.fiberVal _) hv).trans he))
  obtain ⟨L,hL⟩ := smooth_lift d hu
  choose B hB using scalar_family r L
  refine ⟨B, fun z => ?_, ?_⟩
  · simp only [hB]
    exact hb _
  · intro m a
    rw [hB, hL, d.packet_apply]
    rfl

private lemma exists_extending_packet
    [HasFlath] [HaveCuspRealization] [CuspDecay] [HaveMirabolic F]
    (π : UCusp F n) {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal) :
    ∃ (r : Realization π.loc.toFamily), ∃ x,
      Input ψ r x ∧ π.loc.toFamily.IsVacuum x ∧ Extends r x := by
  obtain ⟨d⟩ := HasFlath.data π.base
  obtain ⟨r⟩ := π.exists_realization
  obtain ⟨x,hx,he⟩ := exists_cusp_wh π d r hψ
  let p := d.packet r.toAutoRealization
  obtain ⟨c, hc', hc⟩ := split_cusp π r
  exact ⟨p.toRealization, x,
    ⟨p.rational, ⟨c, hc', fun y => by rw [d.packet_apply]; exact hc _⟩, he⟩,
    d.vacuum hx, packet_extends d _ (cusp_bounded π r) hx⟩

open _root_.MeasureTheory

theorem hasSeed [HasFlath] [HaveCuspRealization] [CuspDecay] [HaveMirabolic F]
    {m : ℕ} [NeZero m]
    [SFinite (unipDHaar n F)] [SFinite (unipDHaar m F)]
    (τ : UCusp F n) (σ : UCusp F m) {z} {A : Family (n+m) F}
    (he : ∀ v, Evaluates (τ.loc.toFamily v) (σ.loc.toFamily v)
      (standardTargets τ.loc σ.loc v) z (A v))
    {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal)
    (hd : ∀ g : MGL n F, detNorm (rat g) = 1) :
    HasSeed n m ψ z A := by
  obtain ⟨r,_,hr,hu,hr'⟩ := exists_extending_packet τ hψ
  obtain ⟨s,_,hs,hw,hs'⟩ := exists_extending_packet σ hψ
  obtain ⟨B⟩ := pairing_of_extends hr' hs' hu hw
  choose E hE using he
  exact B.hasSeed hr hs ⟨E,hE⟩ hd

end OAI.NumberTheory.Langlands.RS.Binary
