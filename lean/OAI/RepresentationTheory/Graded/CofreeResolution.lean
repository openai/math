import OAI.RepresentationTheory.Graded.CofreeComparison

/-!
A twisting cochain defines the differential of a cofree resolution and its comparison map.
-/

/-! Pointwise Koszul calculation (T and kernel adjointness). -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 500000
open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

namespace DgAction

variable {N : Type} [Group N] {R : DilationGroup N}
  {K U Y : Type}
  [AddCommGroup K] [Module ℂ K]
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Y] [Module ℂ Y]
  {D : Complex ℂ K} {C : Complex ℂ U} {CY : Complex ℂ Y}
  {ρ : RationalRep R.O U} {σ : RationalRep R.O Y}
  {s : DgAction (R.form True) D}
  {fit : R.CompatibleAction C ρ} {l : U →ₗ[ℂ] K}

theorem TwistingIdentity.chainCompatible (h : s.TwistingIdentity fit l) :
    ChainCompatible ((R.twistingCochain_tau True).cx fit) D (s.extend l) where
  grade := by
    change Graded.PreservesDegree (tensorL (R.form True).toGrading C.toGrading) _ _
    apply graded_iff.mpr
    intro z t
    induction t with
    | add => simp only [map_add, *]
    | tmul a u =>
      rw [scale_tmul, extend_tmul, extend_tmul, h.grade.scale]
      exact (graded₂_iff.mp s.chainPairing.grade z a (l u)).symm
  d t := by
    induction t with
    | add => simp only [map_add, *]
    | tmul a u =>
      obtain ⟨ι, _, c, w, row⟩ := ρ.orbitExpansion u
      rw [(R.twistingCochain_tau True).d_tmul fit a row, extend_tmul, s.chainPairing.d, h.d row]
      simp only [map_add, map_sum, extend_tmul, s.mul, add_assoc]

theorem twistingIdentity_iff :
    s.TwistingIdentity fit l ↔ ChainCompatible ((R.twistingCochain_tau True).cx fit) D
      (s.extend l) := by
  refine ⟨TwistingIdentity.chainCompatible, fun h => ⟨?_, ?_⟩⟩
  · intro i u hu
    have h1 := (underlyingGrading (R.form True)).unit
    have g := h.grade (degree_tmul h1 hu)
    simpa [s.one] using g
  · intro ι _ u c w row
    have t := h.d (1 ⊗ₜ[ℂ] u)
    rw [(R.twistingCochain_tau True).d_tmul fit _ row, (derives_d (R.form True)).unit,
      show flipSign (R.form True).toGrading 1 = 1 from (underlyingGrading (R.form True)).scale_unit
        minus,
      TensorProduct.zero_tmul] at t
    simpa [s.one] using t.symm

private theorem precomp_twistingIdentity (h : s.TwistingIdentity fit l)
    (fy : R.CompatibleAction CY σ) {f : Y →ₗ[ℂ] U}
    (hf : σ.Intertwines ρ f) (hf' : ChainCompatible CY C f) : s.TwistingIdentity fy (l ∘ₗ f) where
  grade := fun _ _ hv => h.grade (hf'.grade hv)
  d row := by
    simp only [LinearMap.comp_apply, h.d (row.push hf), hf'.d]

section Cofree

private def cofreeMap (ρ : RationalRep R.O U) (l : U →ₗ[ℂ] K) : U →ₗ[ℂ] R.cofree K :=
  l.lTensor _ ∘ₗ ρ.coact

private theorem read_cofreeMap (ρ : RationalRep R.O U) (l : U →ₗ[ℂ] K) (g : N) (u : U) :
    evalTensor g (cofreeMap ρ l u) = l (ρ g u) := by
  change evalTensor g (l.lTensor _ (ρ.coact u)) = _
  rw [← ρ.evalTensor_coact]
  induction ρ.coact u with
  | add => simp only [map_add, *]
  | tmul => simp

private theorem maps_cofreeMap (ρ : RationalRep R.O U) (l : U →ₗ[ℂ] K) :
    ρ.Intertwines (R.cofreeAct K) (cofreeMap ρ l) :=
  fun g u => evalTensor_ext fun x => by simp [read_cofreeMap,ρ.mul]

private theorem cofreeMap_read (t : R.cofree K) :
    cofreeMap (R.cofreeAct K) (evalTensor 1) t = t :=
  evalTensor_ext fun x => by simp [read_cofreeMap]

end Cofree

namespace CofreeComparison

theorem separate (h : s.CofreeComparison fit l) {x y : U}
    (e : ∀ g : N, l (ρ g x) = l (ρ g y)) : x = y := by
  apply h.cofree_bijective.injective
  change cofreeMap ρ l x = cofreeMap ρ l y
  exact evalTensor_ext fun g => by rw [read_cofreeMap,read_cofreeMap,e]

theorem chainCompatible_iff (h : s.CofreeComparison fit l) (fy : R.CompatibleAction CY σ)
    {f : Y →ₗ[ℂ] U} (hf : σ.Intertwines ρ f) :
    ChainCompatible CY C f ↔ s.TwistingIdentity fy (l ∘ₗ f) := by
  refine ⟨precomp_twistingIdentity h.toTwistingIdentity fy hf, fun p => ⟨graded_iff.mpr ?_, ?_⟩⟩
  · intro z y
    apply h.separate
    intro g
    rw [← hf, ← fy.compat, ← fit.compat, ← hf, h.grade.scale]
    exact p.grade.scale z _
  · have e (y) : l (f (CY.d y)) = l (C.d (f y)) := by
      obtain ⟨ι, _, c, w, row⟩ := σ.orbitExpansion y
      have e := p.d row
      simp only [LinearMap.comp_apply, h.d (row.push hf), add_left_inj] at e
      exact e.symm
    intro y
    apply h.separate
    intro g
    rw [← hf, ← fy.d, ← fit.d, ← hf, e]

end CofreeComparison

variable (s)

private def evaluatedDiff : R.cofree K →ₗ[ℂ] K :=
  D.d ∘ₗ evalTensor 1 - TensorProduct.lift (s.action ∘ₗ R.tau True)

/-- The uniquely determined candidate differential. -/
private def cofreeDiff : R.cofree K →ₗ[ℂ] R.cofree K :=
  cofreeMap (R.cofreeAct K) s.evaluatedDiff

private theorem read_cofreeDiff (t : R.cofree K) :
    evalTensor 1 (s.cofreeDiff t) = D.d (evalTensor 1 t) - TensorProduct.lift
      (s.action ∘ₗ R.tau True) t := by
  rw [cofreeDiff, read_cofreeMap, RationalRep.one]
  rfl

private theorem cofreeDiff_maps : (R.cofreeAct K).Intertwines (R.cofreeAct K) s.cofreeDiff :=
  maps_cofreeMap _ _

private theorem cofreeDiff_tmul {ι : Type} [Fintype ι] {f : R.O} {c e : ι → R.O}
    (k : K) (h : CoproductExpansion f c e) :
    s.cofreeDiff (f ⊗ₜ[ℂ] k) = f ⊗ₜ[ℂ] D.d k - ∑ i, c i ⊗ₜ[ℂ] s.action (R.tau True (e i)) k := by
  apply evalTensor_ext
  intro x
  rw [cofreeDiff, read_cofreeMap, evaluatedDiff, LinearMap.sub_apply, LinearMap.comp_apply,
      R.cofree_read, one_mul,
    R.cofree_tmul]
  have hx : R.translate x f = ∑ i, ev x (c i) • e i := h.right_orbitExpansion R.regular x
  simp [hx]

set_option backward.isDefEq.respectTransparency false in
private theorem cofreeDiff_shift :
    Shift (tensorL R.levels D.toGrading) (tensorL R.levels D.toGrading) step s.cofreeDiff := by
  intro i t ht
  refine on_tmul ht (by simp) ?_ ?_
  · intro _ _ ht ht'
    rw [map_add]; exact Submodule.add_mem _ ht ht'
  · rintro a b rfl f hf k hk
    obtain ⟨ι, _, c, e, h, hd⟩ := R.compat_right.homogeneous_coaction hf
    rw [s.cofreeDiff_tmul k ((coproductExpansion_iff R.regular).mpr h)]
    apply @Submodule.sub_mem ℂ (R.cofree K) inferInstance inferInstance
    · rw [add_assoc]; exact degree_tmul hf (D.d_mem hk)
    · apply Submodule.sum_mem
      intro i _
      obtain ⟨n, hc, he, _⟩ := hd i
      rw [show a + b + step = loopDegree n + ((a-loopDegree n+step)+b) by abel]
      exact degree_tmul hc (s.chainPairing.grade ((R.twistingCochain_tau True).graded
            (mem_shiftGrading_add.mpr he)) hk)

private theorem cofreeDiff_square_at_unit (t : R.cofree K) :
    evalTensor 1 (s.cofreeDiff (s.cofreeDiff t)) = 0 := by
  induction t using TensorProduct.inductionOn with
  | add => simp only [map_add, *, add_zero]
  | tmul f k =>
    obtain ⟨ι, _, c, e, h⟩ := R.regular.coproductExpansion f
    rw [s.read_cofreeDiff, s.read_cofreeDiff, map_sub, D.d_sq, TensorProduct.lift.tmul,
      LinearMap.comp_apply, s.chainPairing.d, (R.twistingCochain_tau True).d h, (R.twistingCochain_tau True).flip,
      s.cofreeDiff_tmul k h]
    simp [s.mul]

private theorem cofreeDiff_square (t : R.cofree K) : s.cofreeDiff (s.cofreeDiff t) = 0 := by
  apply evalTensor_ext
  intro x
  simpa [s.cofreeDiff_maps x] using s.cofreeDiff_square_at_unit (R.cofreeAct K x t)

def cofreeResolution : Complex ℂ (R.cofree K) where
  toGrading := tensorL R.levels D.toGrading
  d := s.cofreeDiff
  d_mem := s.cofreeDiff_shift
  d_sq := s.cofreeDiff_square

theorem compatible_cofreeResolution : R.CompatibleAction s.cofreeResolution (R.cofreeAct K) :=
  ⟨(R.cofree_compatible D).compat, s.cofreeDiff_maps⟩

theorem cofreeComparison : s.CofreeComparison s.compatible_cofreeResolution (evalTensor 1) where
  grade := graded_iff.mpr fun z t => by simpa using! R.cofreeComplex_scale D z 1 t
  d {ι _ t c w} row := by
    change _ = evalTensor 1 (s.cofreeDiff t) + _
    rw [s.read_cofreeDiff]
    have e : TensorProduct.lift (s.action ∘ₗ R.tau True) t =
        ∑ i, s.action (R.tau True (c i)) (evalTensor 1 (w i)) := by
      rw [← cofreeMap_read t, cofreeMap, LinearMap.comp_apply, row.coact]
      simp
    rw [e, sub_add_cancel]
  cofree_bijective := by
    change Function.Bijective (cofreeMap (R.cofreeAct K) (evalTensor 1))
    have e : cofreeMap (R.cofreeAct K) (evalTensor 1) = LinearMap.id :=
      LinearMap.ext fun t => cofreeMap_read t
    rw [e]
    exact Function.bijective_id

end DgAction

end

end OAI.RepresentationTheory.Graded
