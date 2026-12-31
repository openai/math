module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Reading
public import OAI.NumberTheory.Langlands.FlowLine
public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.LocalBasic
import OAI.NumberTheory.Langlands.Good
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.UnitaryCore
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# The sign twist and finite-place roots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open WeilDegree

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K] [FullLocal K] [FullLocalBasic K]
  (A : HilbRep (ZF K ι)) [FiniteDimensional ℂ A] (hu : A.Unitary) (v : FinPlace F)

variable (hg : goodAt K ι v {k | A.ρ (1,k) = 1})

omit [Stabilizers K] [FullLocal K] [FullLocalBasic K] in
private lemma rep_iso :
    (A.parameter hu).toParam.rep.Iso A.flowRep :=
  (A.parameter hu).rep_toParam.trans (A.parameter_iso hu)

include hg

omit [FullLocal K] [FullLocalBasic K] in
private lemma good : (A.parameter hu).toParam.GoodAt v := by
  obtain ⟨e⟩ := rep_iso A hu
  intro x hx k hk
  apply LinearMap.ext
  intro y
  apply e.injective
  refine (e.isIntertwining _ _ _ _).trans ?_
  change A.ρ (1,k) (e y) = e y
  rw [show A.ρ (1,k) = 1 from hg x hx k hk]; rfl

private lemma unram (P : Prolong K ι v) :
    ((A.parameter hu).toParam.comp P.locFin).Unramified :=
  (Param.unramified_locFin _ P).mpr (good A hu v hg)

lemma satake {z} (hz : z ∈ frobs K ι v) :
    (A.parameter hu).euler.roots v = (A.ρ z⁻¹).toLinearMap.charpoly.roots := by
  rw [URep.Class.euler, Param.fullEuler_roots, (unram A hu v hg _).eulerRoots_frob,
    ← (good A hu v hg).roots_inv_eq_locFin _ hz]
  exact congrFun (rep_iso A hu).roots z⁻¹

omit hg

private def line (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] (ι : ClosureHom ℚ F)
    (v : FinPlace F) : Param (ZF K ι) :=
  Param.line ((sign v).comp (ZF.gal K ι))

omit [Stabilizers K] [FullLocal K] [FullLocalBasic K] in
private lemma param_twist :
    ((twist A v).parameter (unitary_twist A v hu)).toParam =
      (A.parameter hu).toParam * line K ι v := by
  apply Param.ext
  rw [Param.char_mul, URep.Class.char_toParam, URep.Class.char_toParam, line, Param.char_line]
  funext z
  rw [Pi.mul_apply, HilbRep.parameter_char, HilbRep.parameter_char, twist_apply]
  change LinearMap.trace ℂ A (_ • (A.ρ z).toLinearMap) = _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma split (w : FinPlace F) (hp : w.p = v.p) (hw : w ≠ v) (P : Prolong K ι w) :
    (line K ι v).comp P.locFin = 1 := by
  apply Param.ext
  funext x
  simp [line, P.gal_locFin]
  exact (isSign_sign v).split w P.loc hp hw P.loc_base _

private lemma ram (P : Prolong K ι v) : ((line K ι v).comp P.locFin).eulerRoots = 0 := by
  let L := (line K ι v).comp P.locFin
  have d : L.dim = 1 := by simp [L, line]
  by_contra h
  have hc : L.eulerRoots.card = L.dim := by
    have h1 := L.card_eulerRoots_le
    have h2 : L.eulerRoots.card ≠ 0 := mt Multiset.card_eq_zero.mp h
    omega
  have ht := L.card_eulerRoots_eq.mp hc
  obtain ⟨σ, hσ, ne⟩ := (isSign_sign v).ram P.loc P.loc_base
  have hs := (AbsGal.mem_inertia _ σ).mp hσ
  obtain ⟨w, hw, hd⟩ := LocalWeil.exists_lift_na σ 0 (by simp [hs])
  obtain ⟨x, rfl⟩ := P.proj_surjective w
  rw [P.degree_proj] at hd
  have hx := Param.TrivialOn.char ht (g := (x,1)) ⟨hd, trivial⟩
  rw [d] at hx
  apply ne
  simpa [L, line, P.gal_locFin, hw] using hx

include hg in
lemma roots_at :
    ((twist A v).parameter (unitary_twist A v hu)).euler.roots v = 0 := by
  rw [URep.Class.euler, param_twist A hu, Param.fullEuler_roots, Param.comp_mul,
    (unram A hu v hg _).eulerRoots_mul, ram]
  simp

lemma roots_other (w : FinPlace F) (hp : w.p = v.p) (hw : w ≠ v) :
    ((twist A v).parameter (unitary_twist A v hu)).euler.roots w =
      (A.parameter hu).euler.roots w := by
  rw [URep.Class.euler, param_twist A hu, Param.fullEuler_roots, Param.comp_mul,
    split v w hp hw, mul_one, URep.Class.euler, Param.fullEuler_roots]

omit [FullLocalBasic K] in
lemma nonzero : 0 ∉ (A.parameter hu).euler.roots v := by
  rw [URep.Class.euler, Param.fullEuler_roots]
  exact Param.zero_notMem_eulerRoots _

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading
