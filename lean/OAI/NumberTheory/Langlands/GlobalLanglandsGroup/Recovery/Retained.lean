module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveProjectedMotion.OrbitsProjectedMotion
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Recovers
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ops
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.IsobarCorr
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TensorPowerProof
import OAI.NumberTheory.Langlands.Param.EulerRoots

/-! Sparse levels and original witnesses: data at each retained prime. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open ArithmeticIntersections FundamentalCurve _root_.NumberField

variable [Spine]
variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G] (m : PrimeMotion B.P G) (φ : T.K →ₜ* G) (p : Nat.Primes)

local notation "vp" => FinPlace.ratEquiv.symm p

structure LevelData (ρ : URep.Class G) (X : URep.Class (RZ T.K)) (A : Isobar ℚ) : Prop where
  coeff : A.coeff T.K (.id ℚ) = X.dual
  unramified : A.Unramified vp
  satake (e : B.P.Eval p) : A.satake vp = ρ.toParam.roots (m.h p e)
  bridge (e : B.P.Eval p) :
    ∃ f ∈ frobs T.K (.id ℚ) vp, X.char f = ρ.char (m.h p e)
  first (e : B.P.Eval p) (D : TraceData) : Recovers X D → D.b (p, 1) = ρ.char (m.h p e)

variable [HaveProjectedMotion]

structure Retained : Prop where
  eval : Nonempty (B.P.Eval p)
  good : goodPrime T.K vp {k | φ k = 1}
  pitch (e : B.P.Eval p) (z : T.Z) (hz : z ∈ (T.primePt p e).D)
      (ht : z.1.toAdd = logPrime p) : φ z.2 = m.h p e
  data (ρ : URep.Class G) :
    let X := extended (ρ.comp φ)
    LevelData T m p ρ X (isobar T.K (.id ℚ) X.dual)

variable (hm : m.IsLevel) (hφ : T.Proj m (TimeGroup.map φ)) (hp : p ∈ m.retained)

omit [Spine] [HaveProjectedMotion] in
private theorem logp : Real.log (vp).q = logPrime p := by simp [logPrime]

section

variable {T m φ p}
include hm hφ hp

private theorem power (e : B.P.Eval p) (z : T.Z) (hz : z ∈ (T.primePt p e).D)
    (n : ℤ) (ht : z.1.toAdd = n * logPrime p) :
    φ z.2 = m.h p e ^ n := by
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (HaveProjectedMotion.retained hφ hm hp e hz)
  have hjn : (j : ℝ) * logPrime p = n * logPrime p := by
    rw [← ht]
    simpa [Jet.pitch] using congrArg (fun a => a.1.toAdd) hj
  have : j = n := by exact_mod_cast mul_right_cancel₀ (logPrime_pos p).ne' hjn
  subst j
  exact congrArg Prod.snd hj.symm

private theorem pitch (e : B.P.Eval p) (z : T.Z) (hz : z ∈ (T.primePt p e).D)
    (ht : z.1.toAdd = logPrime p) : φ z.2 = m.h p e := by
  simpa using power hm hφ hp e z hz 1 (by simpa)

private theorem good : goodPrime T.K vp {k | φ k = 1} := by
  intro x hx k hk
  obtain ⟨e,rfl⟩ : x ∈ Set.range (T.primePt p) := by rwa [T.range_primePt]
  show φ k = 1
  simpa using power hm hφ hp e _ hk 0 (by simp)

private theorem bridge (e : B.P.Eval p) :
    ∃ f ∈ frobs T.K (.id ℚ) vp, φ f.2 = m.h p e := by
  have hv : (T.primePt p e).place (.id ℚ) = vp := T.rational_primePt p e
  have ht : Real.log (vp).q ∈ ((T.primePt p e).place (.id ℚ)).times := by
    rw [hv]
    exact (vp).toPlace.period_mem_times
  obtain ⟨f,hf,ht⟩ := (PlacePt.place_times ..).mp ht
  refine ⟨f, ⟨ht, _, hv, hf⟩, ?_⟩
  exact pitch hm hφ hp e _ ((PlacePt.mem_DF ..).mp hf) (ht.trans (logp _))

open URep.Class

variable [Satake.Classify] (ρ : URep.Class G)

private theorem data :
    let X := extended (ρ.comp φ)
    LevelData T m p ρ X (isobar T.K (.id ℚ) X.dual) := by
  intro X
  have hx : X = extended (ρ.comp φ) := rfl
  have hg : X.dual.toParam.GoodAt vp := by
    rw [hx, extended, comp_comp, ← comp_dual, toParam_comp]
    intro x hx k hk
    apply Param.trivialOn_comp_ker
    exact good hm hφ hp x hx k hk
  let I := isobar T.K (.id ℚ) X.dual
  have he : I.coeff T.K _ = X.dual := coeff_isobar ..
  have loc : I.params.finite vp = X.dual.toParam.locFin vp := by
    rw [ParamCorr.params T.K (.id ℚ), Isobar.globalParam, he]
    rfl
  have hu : (X.dual.toParam.locFin vp).Unramified := (unramified_locFin ..).mpr hg
  have hi : I.Unramified vp :=
    (I.unramified_params _).mp (loc.symm ▸ hu)
  have hb (e : B.P.Eval p) : ∃ f ∈ frobs T.K (.id ℚ) vp, X.char f = ρ.char (m.h p e) := by
    obtain ⟨f,hf,h⟩ := bridge hm hφ hp e
    exact ⟨f, hf, by rw [hx, extended, char_comp, char_comp, ← h]; rfl⟩
  refine ⟨he, hi, fun e => ?_, hb, fun e D hd => ?_⟩
  · obtain ⟨f,hf,h⟩ := bridge hm hφ hp e
    rw [← hi.eulerRoots_params, loc, hu.eulerRoots_frob, ← Param.gFrobRoots_eq,
      Param.gFrobRoots, gFrob, hg.roots_inv_eq (LocPlaced.aFrob_mem ..) hf,
      toParam_dual, Param.roots_dual_eq, inv_inv]
    rw [hx, extended, comp_comp, toParam_comp, Param.roots_comp, ← h]
    rfl
  · obtain ⟨f,hf,h⟩ := hb e
    simpa [h] using hd.goodPlaces _ hg f hf

end

include hm hφ hp
theorem retained [Satake.Classify] : Retained T m φ p where
  eval := inferInstance
  good := good hm hφ hp
  pitch := pitch hm hφ hp
  data := data hm hφ hp

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
