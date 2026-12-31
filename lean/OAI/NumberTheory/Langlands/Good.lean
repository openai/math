module

public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.Param.ParamGood
public import OAI.NumberTheory.Langlands.Param.FiniteDefs
import OAI.NumberTheory.Langlands.AverageParam
public import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Slice
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Good places via the local presentation
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open WeilDegree _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (E : Param (ZF K ι))
  {v : FinPlace F} (P : Prolong K ι v)

theorem Param.unramified_iff_of_presentation
    {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
    (f : W × SU2 →ₜ* ZF K ι)
    (hf : Set.range f = P.D)
    (ht : ∀ x, (f x).1 = 1 ↔ deg x.1 = 0) :
    (E.comp f).Unramified ↔ E.GoodAt v := by
  let S := (inertia W).prod (⊤ : Subgroup SU2)
  have : CompactSpace S := isCompact_iff_compactSpace.mp
    (compact_ker.prod (show IsCompact (Set.univ : Set SU2) from isCompact_univ))
  have e : E.comp f = (E.rep.comp f.toMonoidHom).toParam
      (E.isContinuous_rep.comp _ f.continuous) :=
    congrArg (fun q => Param.comp q f) E.toParam_rep.symm
  change (E.comp f).TrivialOn S ↔ _
  rw [e, ← Param.fixedDim_eq_dim, FRep.fixedDim_toParam, FRep.dim_toParam,
      FRep.fixedDim_eq_dim]
  change (∀ ⦃z⦄, z ∈ S → f z ∈ E.rep.ρ.ker) ↔ _
  constructor
  · intro h x hx k hk
    have hz : ((1,k) : ZF K ι) ∈ placeSlice K ι v 0 := ⟨rfl, x,hx,hk⟩
    obtain ⟨c,hc⟩ := exists_conj_mem_DF hz P.place

    have hc' : (1,c) * (1,k) * (1,c)⁻¹ ∈ Set.range f := hf.symm ▸ hc
    obtain ⟨z,hz⟩ := hc'
    have h' : z ∈ S := ⟨(ht z).mp (by simp [hz]), trivial⟩
    change (1,k) ∈ E.rep.ρ.ker
    have hn : E.rep.ρ.ker.Normal := inferInstance
    simpa [hz, mul_assoc] using hn.conj_mem' _ (h h') (1,c)
  · intro h z hz
    have hd : f z ∈ (P.D : Set _) := hf ▸ Set.mem_range_self _
    have ht' := (ht z).mpr hz.1
    generalize f z = y at *
    obtain ⟨t,k⟩ := y
    cases ht'
    exact h _ P.place _ hd

variable [FullLocal K] [FullLocalBasic K]

theorem Prolong.locFin_time_one (x) : (P.locFin x).1 = 1 ↔ deg x.1 = 0 := by
  change (P.locFin x).1.toAdd = 0 ↔ _
  rw [P.time_locFin, LocalWeil.ntime_apply_na, P.degree_proj]
  have hp := Real.log_pos (show (1:ℝ) < resCard v.Comp by exact_mod_cast one_lt_resCard _)
  simp [hp.ne']

theorem Param.unramified_locFin :
    (E.comp P.locFin).Unramified ↔ E.GoodAt v :=
  E.unramified_iff_of_presentation P _ P.range_locFin P.locFin_time_one

theorem Param.eventually_unramified_locFin [PrimeDistribution K] :
    ∀ᶠ v : FinPlace F in cofinite, ∀ Q : Prolong K ι v, (E.comp Q.locFin).Unramified := by
  filter_upwards [E.eventually_goodAt] with v hv Q
  exact (E.unramified_locFin Q).mpr hv

open HasTime _root_.NumberField

theorem Prolong.locFin_time (x) : time (P.locFin x) = time x := by
  change (P.locFin x).1.toAdd = time x.1
  rw [P.time_locFin, LocalWeil.ntime_apply_na, P.degree_proj,
      WeilDegree.time_eq, P.q_eq, FinPlace.resCard_comp]
  rfl

theorem Prolong.locInf_time {u : InfinitePlace F} (P : Prolong K ι u) (x) :
    time (P.locInf x) = time x :=
  congrArg Multiplicative.toAdd (P.time_locInf x)

theorem Prolong.mem_frobs : P.locFin (frob P.W, 1) ∈ frobs K ι v := by
  refine ⟨?_, P.pt, P.place, P.locFin_mem _⟩
  change time (P.locFin _) = _
  rw [P.locFin_time]
  change time (frob P.W) = _
  simp [WeilDegree.time_eq, P.q_eq]

variable {E}
theorem Param.GoodAt.roots_inv_eq_locFin (h : E.GoodAt v) {z} (hz : z ∈ frobs K ι v) :
    E.roots z⁻¹ = (E.comp P.locFin).roots ((frob P.W)⁻¹, 1) := by
  rw [h.roots_inv_eq hz P.mem_frobs, ← map_inv, Param.roots_comp]
  simp
