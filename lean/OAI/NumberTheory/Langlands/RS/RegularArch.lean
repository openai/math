module

public import OAI.NumberTheory.Langlands.ArchGL.Decay.DecayAPI
public import OAI.NumberTheory.Langlands.ArchRS.ArchRSFE
public import OAI.NumberTheory.Langlands.Arch.DecayIntegral.Integral
public import OAI.NumberTheory.Langlands.LocalSB
public import OAI.NumberTheory.Langlands.Tempered
import OAI.NumberTheory.Langlands.HilbRepOps
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.BasicTop
import OAI.Analysis.Langlands.ClosedGraph
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.Mellin

/-!
# Pole regularity input for tempered archimedean tests
-/

public section

namespace OAI.NumberTheory.Langlands.RS

open Analysis.Langlands RepresentationTheory.Langlands

open MGL _root_.MeasureTheory Arch ArchRS
open scoped ComplexConjugate SchwartzMap

private lemma lift_smooth {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    {p q : HilbRep G} (T : p ≃ₗᵢ⋆[ℂ] q) (h : ∀ g x, T (p.ρ g x) = q.ρ g (T x)) :
    ∃ S : p.Smooth →L[ℝ] q.Smooth, ∀ x, (S x).val = T x := by
  let L : p →L[ℝ] q :=
    { toFun := T
      map_add' := map_add _
      map_smul' := map_real_smul T T.continuous
      cont := T.continuous }
  refine closedGraph_factor (q.sVal.restrictScalars ℝ) HilbRep.Smooth.val_injective
    (L.comp (p.sVal.restrictScalars ℝ)) (fun x => ⟨⟨T x, ?_⟩, rfl⟩)
  simp_rw [← h]
  exact x.property.clm L

attribute [local instance low] archAlgebra LocalFld.finiteDimensional
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}

private lemma conjugate_wh {p q : HilbRep (MGL n K)}
    (e : p ≃ₗᵢ⋆[ℂ] q) (he : ∀ g x, e (p.ρ g x) = q.ρ g (e x))
    {ψ : AddCharacter K} {L : p.Smooth →L[ℂ] ℂ} (hL : L ∈ wh ψ p) :
    ∃ S ∈ wh ψ⁻¹ q,
      Set.range (fun y => coeff S y) =
        Set.range (fun x g => conj (coeff L x g)) := by
  obtain ⟨a,ha⟩ := lift_smooth e he
  have he' (g) (y) : e.symm (q.ρ g y) = p.ρ g (e.symm y) := by
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨b,hb⟩ := lift_smooth _ he'
  have hρ (g) (y) : b (q.sρ g y) = p.sρ g (b y) := by
    ext
    rw [hb, q.val_sρ, p.val_sρ, hb, he']
  let S : q.Smooth →L[ℂ] ℂ :=
    { toFun := fun y => conj (L (b y))
      cont := (Complex.continuous_conj.comp (L.continuous.comp b.continuous))
      map_add' := by intros; simp
      map_smul' := by
        intro c y
        have : b (c • y) = conj c • b y := by
          ext
          simp [hb, map_smulₛₗ]
        simp [this] }
  refine ⟨S, (mem_wh ..).mpr (fun u y => ?_), ?_⟩
  · change conj (L (b _)) = _ * conj (L (b y))
    rw [hρ, (mem_wh ..).mp hL, map_mul, AddCharacter.conj_whit, AddCharacter.whit_inv]
  · have hs (y) : coeff S y = fun g => conj (coeff L (b y) g) := by
      funext g
      change conj (L (b (q.sρ g y))) = _
      rw [hρ, coeff_apply]
    apply Set.Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      exact ⟨_, (hs y).symm⟩
    · rintro _ ⟨x,rfl⟩
      refine ⟨a x, ?_⟩
      have : b (a x) = x := by ext; rw [hb, ha, e.symm_apply_apply]
      dsimp only
      rw [hs, this]

variable [MeasurableSpace K] [BorelSpace K] [DecayIntegral] [CrudeWh]

private lemma strip {W W' : MGL n K → ℂ}
    (h : Decay 0 W) (h' : Decay 0 W') (c : Continuous W) (c' : Continuous W')
    (φ : 𝓢(Fin n → K, ℂ)) (s : ℂ) (hs : 0 < s.re) :
    Integrable (bFn .equal W W' φ s) (unipLocalQ n K) ∧
    Integrable (bFn .equal (tilde W) (tilde W') φ s) (unipLocalQ n K) := by
  have hi {D E : MGL n K → ℂ} (d : Decay 0 D) (e : Decay 0 E)
      (hd : Continuous D) (he : Continuous E) :
      Integrable (bFn .equal D E φ s) (unipLocalQ n K) :=
    DecayIntegral.integrable _ le_rfl le_rfl d e _ (by simpa)
      ((((hd.mul he).mul (φ.continuous.comp continuous_lastRow)).mul
        (continuous_nu s)).measurable)
  exact ⟨hi h h' c c',
    hi (CrudeWh.tilde h) (CrudeWh.tilde h')
      (c.comp (continuous_const.mul continuous_contragredient))
      (c'.comp (continuous_const.mul continuous_contragredient))⟩

lemma regular_arch [PrincipalDense] [ArchGL.Decay] [OverlapFE]
    (p : HilbDual (MGL n K)) (ht : p.Tempered) (hne : stdCharacter K ≠ 1)
    {L : p.rep.Smooth →L[ℂ] ℂ} (hL : L ∈ wh (stdCharacter K) p.rep)
    (x) {φ} (hφ : IsLocalSB φ) :
    ∃ I : Mer, IsIntegral .equal (unipLocalQ n K)
      (coeff L x) (fun g => conj (coeff L x g)) φ I ∧ I ∈ Mer.Reg 1 := by
  obtain ⟨φ, rfl⟩ := isLocalSB_iff_of_real.mp hφ
  obtain ⟨χ,hχ⟩ := PrincipalDense.exists_dense _ p.unitary p.irred
  obtain ⟨μ,hμ⟩ := PrincipalDense.exists_dense _ p.unitary.conj p.irred.conj
  obtain ⟨S,hS,he⟩ := conjugate_wh (q := p.rep.conj) (InnerProductSpace.toDual ℂ _)
    (fun g x => (p.rep.conj_ρ g x).symm) hL
  have d (v) := ArchGL.Decay.tempered (p.tempered_arch.mp ht) _ hne _ (coeff_mem hL v)
  have d' (w) : Decay 0 (coeff S w) := by
    obtain ⟨v,hv⟩ := he.le ⟨w,rfl⟩
    dsimp only at hv
    rw [← hv]
    simpa [Decay] using d v
  have hi v w := strip (d v) (d' w)
    (CrudeWh.continuous (coeff_mem hL v))
    (CrudeWh.continuous (coeff_mem hS w))
  obtain ⟨y,hy⟩ := he.ge ⟨x,rfl⟩
  dsimp only at hy
  rw [← hy]
  obtain ⟨I,hI,_⟩ := OverlapFE.hasFE .equal hχ hμ hL hS 0 (by norm_num) hi x y φ
  exact ⟨I,hI,(hI.agrees (fun s hs => (hi x y φ s hs).1) (by simp)).1⟩

end OAI.NumberTheory.Langlands.RS
