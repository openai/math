module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Pre
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Line
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Passage
import OAI.NumberTheory.Langlands.AddCharacter.Scale
import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.ConductorBasic

/-!
# Working with the standard character

Including reduction of the Weil epsilon axiom and pair compatibility to this case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec

open BZ FiniteRS

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

def std (r : ScRec K) (P : WDParam K) := r.pre (stdCharacter K) P

def phase (r : ScRec K) (f : ClosureHom K L) (hf : Continuous f.base) (χ : LocalChar L) :
    MerUnits :=
  r.std ((χ.toParam.ind (LocalWeil.map f hf)).sp 0) / χ.epsilon (stdCharacter L)

variable (r : ScRec K)

omit [IsUltrametricDist L] in
lemma phase_transport {M : Type} [NontriviallyNormedField M] [LocalFld M]
    [LocalReciprocity] [LocalTate]
    (f : ClosureHom K L) (hf : Continuous f.base) (χ : LocalChar L) (p : Passage L M) :
    r.phase (p.f.comp f) (p.cont.comp hf) (χ.transport p.e) = r.phase f hf χ := by
  erw [phase,phase,← Line.ind_trans f hf p.f p.cont,p.toParam,p.ind_comp,
    ← Passage.tate p.e χ (stdCharacter_ne_one L),
    (p.trace _).unique (Line.trace_std p.cont)]

def WeilPre (ψ : AddCharacter K) (P : Param (LocalWeil K)) : MerUnits :=
  r.pre ψ (P.sp 0)

/-- The pair property at (π,τ) in terms of the pre-epsilon and standard ψ. -/
def Matches (π τ : Irr K) : Prop :=
  r.std (r.extend π * r.extend τ) = pairEpsilon (stdCharacter K) π τ

variable [Formal K] [PairTheory]

lemma std_add [Classification K] (P Q : WDParam K) :
    r.std (P + Q) = r.std P * r.std Q :=
  r.pre_add (stdCharacter_ne_one K) P Q

lemma std_zero [Classification K] : r.std 0 = 1 := by
  simpa using r.std_add 0 0

lemma std_sum [Classification K] {ι : Type*} (s : Finset ι) (x : ι → WDParam K) :
    r.std (∑ i ∈ s, x i) = ∏ i ∈ s, r.std (x i) := by
  classical
  induction s using Finset.induction_on <;> simp [std_zero, *,std_add]

lemma std_line (χ : LocalChar K) :
    r.std (χ.toParam.sp 0) = χ.epsilon (stdCharacter K) :=
  r.pre_line (stdCharacter_ne_one K) _

lemma pre_unram {ψ : AddCharacter K} (hψ : ψ ≠ 1) (h : ψ.conductor = 0)
    {P : WDParam K} (hp : P.Unramified) : r.pre ψ P = 1 := by
  have hr := Formal.isRec r
  obtain ⟨π,rfl⟩ := hr.bijective.surjective P
  rw [pre_extend]
  refine PairSpherical.epsilon hψ h ((hr.unramified π).mp hp) ?_
  rw [← hr.unramified, hr.ofChar,LocalChar.toParam_one,Param.one_sp_zero]
  exact Param.unramified_one

variable [LocalReciprocity]

lemma matches_spherical {π τ : Irr K} (hπ : π.Spherical) (hτ : τ.Spherical) :
    r.Matches π τ := by
  have hr := Formal.isRec r
  obtain ⟨ψ,hψ,h⟩ := AddCharacter.exists_conductor_eq (stdCharacter_ne_one K) 0
  obtain ⟨a,e⟩ := AddCharacter.exists_unit_scale hψ (stdCharacter_ne_one K)
  rw [Matches,std,← e]
  apply pre_pair_scale _ hψ
  rw [r.pre_unram hψ h,PairSpherical.epsilon hψ h hπ hτ]
  exact ((hr.unramified π).mpr hπ).mul ((hr.unramified τ).mpr hτ)

lemma good_of_matches
    (h : ∀ ψ, ψ ≠ 1 → IsWeilEpsilon ψ (r.WeilPre ψ))
    (hm : ∀ σ τ : UPCusp K, r.Matches σ.toIrr τ.toIrr) :
    r.Good := by
  intro ψ hψ σ τ
  rw [(isWeilEpsilon_of_exists ⟨_,h ψ hψ⟩).unique (h ψ hψ)]
  obtain ⟨a,rfl⟩ := AddCharacter.exists_unit_scale (stdCharacter_ne_one K) hψ
  rw [WeilPre,← Param.sp_zero_mul_sp,← Formal.usc,← Formal.usc]
  exact r.pre_pair_scale (stdCharacter_ne_one K) _ _ (hm σ τ) a

variable [LocalTate]

lemma phase_norm (f : ClosureHom K L) (hf : Continuous f.base) (χ : LocalChar L) (s : ℂ) :
    r.phase f hf (χ * LocalChar.normPow L s) = (r.phase f hf χ).translate s := by
  rw [phase,phase,← Line.twist_ind_line,← Param.twist_sp,std,std,
    pre_twist _ (stdCharacter_ne_one _), LocalTateAt.epsilon_mul_normPow _ (stdCharacter_ne_one _),
    map_div]

omit [IsUltrametricDist L] in
lemma scaled_indLine (f : ClosureHom K L) (hf : Continuous f.base) (χ : LocalChar L)
    (hc : r.phase f hf χ = r.phase f hf 1)
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) {φ : AddCharacter L} (ht : Line.Trace ψ φ f) :
    r.WeilPre ψ (χ.toParam.ind (LocalWeil.map f hf)) /
      r.WeilPre ψ (Param.ind 1 (LocalWeil.map f hf)) =
      χ.epsilon φ / (1 : LocalChar L).epsilon φ := by
  let P := (χ.toParam.ind (LocalWeil.map f hf)).sp 0
  let Q := (Param.ind 1 (LocalWeil.map f hf)).sp 0
  have hc' : r.pre (stdCharacter K) P / r.pre (stdCharacter K) Q =
      χ.epsilon (stdCharacter L) / (1 : LocalChar L).epsilon (stdCharacter L) :=
    div_eq_div_iff_div_eq_div.mpr hc
  change r.pre ψ P / r.pre ψ Q = _
  obtain ⟨a,rfl⟩ := AddCharacter.exists_unit_scale (stdCharacter_ne_one K) hψ
  let b := Units.map f.base.toMonoidHom a
  obtain ⟨w,hw⟩ := (LocalReciprocity.isTopAb_classGeom K).surjective a
  have d : P.dim = Q.dim := by simp [P,Q,Param.dim_ind _ (Line.good ..)]
  have det : P.detUnit (w,1) = Q.detUnit (w,1) * χ b := by
    apply Units.ext
    change P.det _ = Q.det _ * _
    unfold P Q
    rw [Param.sp_zero,Param.sp_zero,Param.det_comp,Param.det_comp]
    simpa [b,hw] using LocalChar.det_ind_toParam f hf χ w
  have e : φ = (stdCharacter L).scale b := ht.unique (Line.trace_scale hf a)
  rw [e, LocalTateAt.epsilon_scale _ (stdCharacter_ne_one L),
    LocalTateAt.epsilon_scale _ (stdCharacter_ne_one L),
    r.pre_scale (stdCharacter_ne_one K) P a (g := (w,1)) hw,
    r.pre_scale (stdCharacter_ne_one K) Q a (g := (w,1)) hw,det,d]
  rw [map_mul]
  simp only [mul_div_mul_comm,hc']
  simp

lemma isWeilPre [Classification K]
    (h : ∀ {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
      (f : ClosureHom K L) (hf : Continuous f.base) (χ : LocalChar L),
      r.phase f hf χ = r.phase f hf 1)
    (ψ : AddCharacter K) (hψ : ψ ≠ 1) :
    IsWeilEpsilon ψ (r.WeilPre ψ) where
  add P Q := by rw [WeilPre,Param.add_sp,r.pre_add hψ];rfl
  line := r.pre_line hψ
  indLine f hf χ _ ht := r.scaled_indLine _ _ _ (h f hf χ) hψ ht

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec
