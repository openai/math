module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison
public import OAI.NumberTheory.Transcendence.MixedTate.Twists.Adapted
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XMatch
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Statement
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Independence
import OAI.NumberTheory.Transcendence.Fields.Core

/-! # Twist values lie on independent lines -/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open Modularity Elliptic Groups

section Rows

variable {ι : Type}

lemma rows_ai {P : ι → GL (Fin 2) ℂ}
    (h : zClosureOver Fsol {P} = {q | ∀ i, (q i).val.det = (P i).val.det}) :
    AlgebraicIndependent Fsol (fun x : ι × Fin 2 => P x.1 0 x.2) := by
  let row (g : ι → GL (Fin 2) ℂ) (x : ι × Fin 2) := g x.1 0 x.2
  change AlgebraicIndependent _ (row P)
  rw [ai_iff_zClosureOver, (show Regular row by unfold row; fun_prop).zClosureOver_eq_image
    (fun _ _ _ => rfl) h]
  apply Set.eq_univ_of_univ_subset
  rw [← zClosure_pi_grid (u := fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl)]
  apply zClosure_mono
  intro y hy
  let m i := !![y (i,0), y (i,1);0,(P i).val.det / y (i,0)]
  have md (i) : (m i).det = (P i).val.det := by
    rw [det_fin_two]
    simp [m, mul_div_cancel₀ _ (show y (i,0) ≠ 0 from hy _)]
  refine ⟨fun i => GeneralLinearGroup.mkOfDetNeZero _ (by rw [md i]; exact (P i).det_ne_zero),
    md,?_⟩
  funext ⟨i,k⟩
  fin_cases k <;> rfl

variable [Finite ι] [Geo.Mixed] [MotiveMatch] {E : ι → EC ℚ}

lemma v_ai (ell : PeriodTheorem) (h : Independent fun i => (geo (E i)).agp)
    (U : ∀ i, Adapted (E i)) :
    AlgebraicIndependent Fsol (fun x : ι × Fin 2 => (U x.1).v x.2) := by
  have ai := rows_ai (ell.generic h (fun i => (U i).lifted.hsys.dual)
    (fun i => (MotiveMatch.av (geo (E i)).av _).mpr ⟨_,rfl⟩))
  refine (congrArg (fun f => AlgebraicIndependent Fsol f) ?_).mpr ai
  funext x
  rw [Adapted.v, ← Adapted.lifted_period]
  rfl

end Rows

open MumfordTate Modular.Weight

lemma sign_cases (s) : sign s = 1 ∨ sign s = -1 := by
  unfold sign; split <;> simp

lemma exists_assoc (modul : EC.ModularityTheorem) (E : EC ℚ) :
    ∃ f, Associated E f := by
  obtain ⟨f,eps,hf⟩ := modul E.toWeierstrassCurve
  exact ⟨f,eps,funext hf⟩

structure Inputs : Prop where
  modul : EC.ModularityTheorem
  eu : EC.EulerGoodTheory
  ks : CForms.Kuga.KSInputs
  mel : MellinInput

namespace Adapted

variable [Geo.Mixed] [ConjJump] [FrameMixed] [Arith.Local.FrobeniusDensity]
  [ECTrace] [Deep.AbsoluteComparison]
  {E : EC ℚ} (U : Adapted E) (h : Inputs)

include h

lemma line_info (s) :
    ∃ z : ℂ, z ≠ 0 ∧ line U.v (sign s) = Submodule.span qbar {z} := by
  have hv := U.matches_coeff h.eu Deep.comparisonPP
  obtain ⟨_,⟨_,input⟩,-⟩ := h.ks Deep.comparisonPP inferInstance
  obtain ⟨j,hj⟩ := hv.hol.exists_sign (sign s)
  have hx := (sysRule Deep.comparisonPP ⊥).geometric_rat U.r
  refine ⟨_, hj, le_antisymm (hv.line_le hv input hx hx _ (sign_cases _) j hj) ?_⟩
  exact Submodule.span_singleton_le_iff_mem .. |>.mpr (Submodule.subset_span ⟨j,rfl⟩)

lemma generates {s z} (hz : z ≠ 0) (hm : z ∈ line U.v (sign s)) :
    line U.v (sign s) = Submodule.span qbar {z} := by
  obtain ⟨w,-,hw⟩ := U.line_info h s
  rw [hw] at hm ⊢
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hm
  have ha : a ≠ 0 := fun e => hz (by rw [e,zero_smul])
  exact (Submodule.span_singleton_smul_eq ha.isUnit _).symm

lemma dirichlet_mem' [Theory] {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (s) (hc : χ (-1) = sign s) :
    center (dirichlet (coeff E) χ) ∈ line U.v (sign s) := by
  obtain ⟨g,-,hg⟩ := exists_assoc h.modul E
  let f := two.symm g
  have e : f.a = coeff E := hg
  apply (e ▸ dirichlet_mem h.ks Deep.comparisonPP inferInstance h.mel f _
    (by rw [e]; exact U.matches_coeff h.eu _) ((sysRule _ _).geometric_rat U.r)
    χ (sign s) (sign_cases s) hc)
  intro k
  rw [e, coeff]
  exact ⟨E.LFunction k, by push_cast; rfl⟩

lemma values_mem [Theory] [AGp.ExpTheory] {s z} (hz : z ∈ values E s) :
    z ∈ line U.v (sign s) := by
  rcases hz with ⟨f, hf, m, hm, χ, hc, rfl⟩|⟨D,hs,E',hD,rfl⟩
  · rw [hf.2]
    have : NeZero m := ⟨hm.ne'⟩
    exact U.dirichlet_mem' h χ s hc
  · obtain ⟨V⟩ := nonempty E'
    rw [← hs]
    apply U.twist V hD
    rw [← dirichlet_one (coeff E')]
    exact V.dirichlet_mem' h _ 0 (by
      rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim .., map_one]
      simp [sign])

lemma line_ai {ι : Type} [Finite ι] [MotiveMatch]
    (ell : PeriodTheorem) {E : ι → EC ℚ} (he : Independent fun i => (geo (E i)).agp)
    (U : ∀ i, Adapted (E i))
    (y : ι × Fin 2 → ℂ) (hy : ∀ i, y i ≠ 0 ∧ y i ∈ line (U i.1).v (sign i.2)) :
    AlgebraicIndependent Fsol y := by
  apply (v_ai ell he U).replace_finite
  let K := IntermediateField.adjoin Fsol (Set.range y)
  rintro ⟨i,j⟩
  have m (s) : (U i).v j + sign s * conj ((U i).v j) ∈ K := by
    have : (U i).v j + sign s * conj ((U i).v j) ∈ line (U i).v (sign s) :=
      Submodule.subset_span ⟨j,rfl⟩
    rw [(U i).generates h (hy (i,s)).1 (hy (i,s)).2] at this
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp this
    rw [← ha]
    exact K.mul_mem (K.algebraMap_mem ⟨_,Fsol.algebraMap_mem a⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_,rfl⟩)
  have hm : (U i).v j ∈ K := by
    convert K.div_mem (K.add_mem (m 0) (m 1)) (ofNat_mem K 2) using 1
    simp [sign]
    ring
  exact isAlgebraic_algebraMap (⟨_,hm⟩ : K)

end Adapted

theorem TwistTheorem.assemblyStep [Geo.Mixed] [ConjJump] [FrameMixed]
    [Arith.Local.FrobeniusDensity] [ECTrace] [Deep.AbsoluteComparison]
    [Theory] [AGp.ExpTheory] [MotiveMatch]
    (modul : EC.ModularityTheorem) (eu : EC.EulerGoodTheory) (ks : CForms.Kuga.KSInputs)
    (mel : MellinInput) (ell : PeriodTheorem) : TwistTheorem := by
  classical
  have inp : Inputs := ⟨modul,eu,ks,mel⟩
  refine ⟨quadratic_exists, Quadratic.unique, ?_, ?_, ?_, ?_, ?_⟩
  · intro E
    obtain ⟨f,hf⟩ := exists_assoc modul E
    exact ⟨f,hf,fun _ hg => two.symm.injective
      (Theory.a_injective (hg.2.trans hf.2.symm))⟩
  · intro E
    obtain ⟨f,hf⟩ := exists_assoc modul E
    rw [← hf.2, ← dirichlet_one f.a]
    exact mel.has (two.symm f) _
  · exact fun f _ _ χ => mel.has (two.symm f) χ
  · intro E s x y hx hy hn
    obtain ⟨U⟩ := Adapted.nonempty E
    have h := U.values_mem inp hx
    rw [U.generates inp hn (U.values_mem inp hy)] at h
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    rw [show x / y = a from (div_eq_iff hn).mpr ha.symm]
    exact a.property
  · intro ι _ E nonCM hp S x hx hn
    have he : Independent (fun i => (geo (E i)).agp) :=
      ⟨fun i => ⟨(geo (E i)).av,(geo (E i)).dim_agp⟩, nonCM, hp⟩
    let U (i) := (Adapted.nonempty (E i)).some
    choose z hz hz' using fun (i : ι × Fin 2) => (U i.1).line_info inp i.2
    let y i := if h : i ∈ S then x ⟨i,h⟩ else z i
    rw [show x = y ∘ Subtype.val from funext fun i => by simp [y]]
    refine (Adapted.line_ai inp ell he U y ?_).comp _ Subtype.val_injective
    intro i
    dsimp [y]
    split
    · rename_i h
      exact ⟨hn _, (U i.1).values_mem inp (hx ⟨i,h⟩)⟩
    · rw [hz' i]
      exact ⟨hz i,Submodule.mem_span_singleton_self _⟩

end OAI.NumberTheory.Transcendence.MixedTate.Twists
