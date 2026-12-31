module

public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.HilbRep.LocalSmooth
public import OAI.NumberTheory.Langlands.AutoApprox
import OAI.NumberTheory.Langlands.FlathSmooth
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.LevelProj
import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
import OAI.Analysis.Langlands.Barycenter

/-!
# Cyclicity and slicing

Every nonzero continuous-on-levels linear map from smooth vectors of
an irreducible unitary representation detects some pure tensor, by
cyclicity (use smoothing to upgrade Hilbert density). Hence one can
slice at any chosen place.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Analysis.Langlands

open Filter _root_.MeasureTheory MGL Topology _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

local notation "G" => MGL n (Adele F)

section

variable {π : HilbRep (MGL n (Adele F))} (S : AutoApprox n F)
    (T : π.ASmooth →ₗ[ℂ] E)
    (hc : ∀ m, 0 < m → Continuous (fun v : π.aLevel m => T v))

include hc

lemma op_zero (i) (v : π.ASmooth) (h : ∀ g, T (π.aρ g v) = 0) :
    T (S.op π i (π.aVal v)) = 0 := by
  have := S.probability i
  let w := S.op π i (π.aVal v)
  obtain ⟨m, hm, hv⟩ := π.exists_level v
  obtain ⟨d, hd, hle⟩ :=
    HilbRep.exists_level_mapsTo hm ((S.compact i).insert (1 : G))
  have hv' : v ∈ π.aLevel d := by
    rw [← π.aρ_one v]
    exact hle π _ (Set.mem_insert _ _) hv
  let M₀ : π.aLevel d →L[ℂ] E :=
    ⟨T.comp (π.aLevel d).subtype, hc d hd⟩
  let M := (M₀.comp (π.toLevel hd)).restrictScalars ℝ
  have me (x : π.ASmooth) (hx : x ∈ π.aLevel d) : M x.val = T x :=
    congrArg T (π.toLevel_id hd hx)
  let L := π.arch.sVal.restrictScalars ℝ
  let f (g) := (π.aρ g v).val
  have cf : Continuous f := (π.continuous_aρ v).subtype_val
  have he : L w.val = ∫ g, L (f g) ∂S.μ i := by
    change π.aVal (S.op _ _ _) = ∫ g, π.aVal (π.aρ g v) ∂_
    simp only [S.aVal_op, π.aVal_aρ]
  have hzero : ∀ᵐ g ∂S.μ i, M (f g) = 0 :=
    (S.ae_mem i).mono fun g hg =>
      (me _ (hle π _ (Set.mem_insert_of_mem _ hg) hv)).trans (h g)
  have hi : Integrable (fun g => L (f g)) (S.μ i) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (S.ae_mem i)]
    exact (L.continuous.comp cf).continuousOn.integrableOn_compact (S.compact i)
  rw [← me w (S.preserves _ _ hv'),
      Barycenter.average_eq L (fun _ _ => HilbRep.Smooth.ext) ((S.compact i).image cf)
        ((S.ae_mem i).mono fun g hg => ⟨g, hg, rfl⟩) hi he M ((integrable_zero _ _ _).congr (EventuallyEq.symm hzero))]
  exact integral_eq_zero_of_ae hzero

include S in
lemma cyclic_detect (hi : π.Irred) (hne : T ≠ 0)
    (v : π.ASmooth) (hv : π.aVal v ≠ 0) :
    ∃ g, T (π.aρ g v) ≠ 0 := by
  by_contra! h
  apply hne
  have hz i x : T (S.op π i x) = 0 := by
    let t := T.comp (S.op π i).toLinearMap
    have ct : Continuous t := (hc _ (S.m_pos i)).comp
      ((S.op π i).continuous.subtype_mk (S.mem π i))
    refine closure_minimal ?_ (isClosed_eq ct continuous_const) (hi.dense_cyclic hv x)
    change π.cyclic (π.aVal v) ≤ LinearMap.ker t
    rw [HilbRep.cyclic, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    change T (S.op π i (π.ρ g (π.aVal v))) = 0
    rw [← π.aVal_aρ]
    exact op_zero S T hc i _ (fun g' => by rw [← π.aρ_mul]; exact h _)
  ext w
  obtain ⟨m, hm, hw⟩ := π.exists_level w
  have ht : Tendsto (fun i => (⟨_, S.preserves π i hw⟩ : π.aLevel m))
      atTop (𝓝 ⟨w, hw⟩) := tendsto_subtype_rng.mpr (S.tendsto_smooth π w)
  have ht' : Tendsto (fun i => T (S.op π i (π.aVal w))) atTop (𝓝 (T w)) :=
    ((hc m hm).tendsto _).comp ht
  simp only [hz] at ht'
  exact tendsto_nhds_unique ht' tendsto_const_nhds

end

variable [HaveAutoApprox] {σ : HilbDual (MGL n (Adele F))}
  (T : σ.rep.ASmooth →ₗ[ℂ] E)
  (hc : ∀ m, 0 < m → Continuous (fun z : σ.rep.aLevel m => T z))
  (hne : T ≠ 0)

include hc hne

lemma pure_detect (p : FlathData σ) :
    ∃ (x : σ.loc.Vectors) (v : σ.rep.ASmooth),
      (∀ w, x w ∈ (σ.loc w).rep.localSmooth) ∧ σ.rep.aVal v = p.pure x ∧ T v ≠ 0 := by
  obtain ⟨x, -, hs, -, hx⟩ := p.exists_good_smooth
  obtain ⟨v, hv⟩ := p.pure_mem_aVal hs
  change σ.rep.aVal v = _ at hv
  obtain ⟨S⟩ := HaveAutoApprox.exists_data n F
  obtain ⟨g, hg⟩ := cyclic_detect S T hc σ.irred hne v (by rwa [hv])
  exact ⟨_, _, fun w => (σ.loc w).rep.ρ_mem_localSmooth _ (hs w),
    (σ.rep.aVal_aρ _ _).trans ((congrArg _ hv).trans (p.ρ_pure g x)), hg⟩

variable [HasFlath]

public theorem slice_finite (v : FinPlace F) :
    ∃ j : (σ.loc v).rep.sm →ₗ[ℂ] σ.rep.ASmooth,
      (∀ g y, j ((σ.loc v).rep.sm.ρ g y) = σ.rep.aρ (single v g) (j y)) ∧
      ∃ y, T (j y) ≠ 0 := by
  classical
  obtain ⟨p⟩ := HasFlath.data σ
  obtain ⟨x, z, hs, he, hz⟩ := pure_detect T hc hne p
  let j₀ := (p.slice x v).toLinearMap.comp (σ.loc v).rep.smVal
  have hh y : ∃ w, σ.rep.aVal w = j₀ y := by
    change j₀ y ∈ σ.rep.aVal.range
    refine p.pure_mem_aVal (x := Function.update x v.toPlace _) ?_
    intro w
    by_cases ew : w = v.toPlace
    · subst w; rw [Function.update_self]
      exact (σ.loc v).rep.smVal_mem_localSmooth y
    rw [Function.update_of_ne ew]
    exact hs _
  choose j hj using hh
  let L : (σ.loc v).rep.sm →ₗ[ℂ] σ.rep.ASmooth :=
    { toFun := j
      map_add' := fun a b => σ.rep.aVal_injective (by simp [hj])
      map_smul' := fun c a => σ.rep.aVal_injective (by simp [hj]) }
  refine ⟨L, fun g y => ?_, ?_⟩
  · apply σ.rep.aVal_injective
    rw [σ.rep.aVal_aρ]
    change σ.rep.aVal (j _) = σ.rep.ρ _ (σ.rep.aVal (j y))
    rw [hj, hj]
    exact p.slice_ρ x v g _
  · have h := hs v
    rw [HilbRep.localSmooth_nonarch] at h
    let y : (σ.loc v).rep.sm := ⟨_, h⟩
    have hy : L y = z := by
      refine σ.rep.aVal_injective ((hj y).trans ?_)
      change p.pure (Function.update x v.toPlace (x v)) = _
      simpa using he.symm
    exact ⟨y, by rwa [hy]⟩

public theorem slice_arch (v : InfinitePlace F) :
    ∃ m, 0 < m ∧ ∃ j : (σ.loc v).rep.Smooth →L[ℂ] σ.rep.aLevel m,
      (∀ g y, (j ((σ.loc v).rep.sρ g y)).val = σ.rep.aρ (single v g) (j y)) ∧
      ∃ y, T (j y) ≠ 0 := by
  classical
  obtain ⟨p⟩ := HasFlath.data σ
  obtain ⟨x, z, hs, he, hz⟩ := pure_detect T hc hne p
  obtain ⟨m, hm, j, hj⟩ := p.exists_pure_update_aLevel (fun w => by
    obtain ⟨k, hk, e⟩ := σ.rep.exists_level w
    exact ⟨_, hk.ne', e⟩) hs v
  refine ⟨m, Nat.pos_of_ne_zero hm, j, fun g y => ?_, ?_⟩
  · apply σ.rep.aVal_injective
    rw [σ.rep.aVal_aρ, hj, hj]
    exact p.slice_ρ x v g _
  · have h := hs v
    rw [HilbRep.localSmooth_arch] at h
    obtain ⟨y, hy⟩ := h
    change y.val = x v at hy
    have hy' : (j y).val = z := by
      refine σ.rep.aVal_injective ((hj y).trans ?_)
      rw [hy, Function.update_eq_self, he]
    exact ⟨y, by rwa [hy']⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
