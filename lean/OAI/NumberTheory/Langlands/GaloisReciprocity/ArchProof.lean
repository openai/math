module

public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.ArchUnitary
import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.Param.ArchInd
import OAI.NumberTheory.Langlands.ArchMap

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Parity
import OAI.NumberTheory.Langlands.Param.IndMore
import OAI.NumberTheory.Langlands.Param.Rigidity
import OAI.NumberTheory.Langlands.ParamInd

/-!
# Arch weight and global parameter rules
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands

open _root_.NumberField Langlands.GlobalLanglandsGroup
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

open InfinitePlace Langlands.NumberField.InfinitePlace
open NumberField.ComplexEmbedding (conjugate)

omit [NumberField F] in
/-- Group the sum over extending embeddings by place. -/
lemma sum_lifting {M : Type*} [AddCommMonoid M]
    (f : F →+* E) (τ : F →+* ℂ) (k : (E →+* ℂ) → M)
    (q : {w : InfinitePlace E // w.comap f = mk τ} → M)
    (h : ∀ (σ : E →+* ℂ) (hs : σ.comp f = τ),
      q ⟨mk σ, congrArg mk hs⟩ =
        k σ + if (mk τ).IsReal ∧ ¬ (mk σ).IsReal then k (conjugate σ) else 0) :
    ∑ σ : {σ : E →+* ℂ // σ.comp f = τ}, k σ.1 = ∑ w, q w := by
  let pr : {σ : E →+* ℂ // σ.comp f = τ} → {w : InfinitePlace E // w.comap f = mk τ} :=
    fun σ => ⟨mk σ.1, congrArg mk σ.2⟩
  rw [← Finset.sum_fiberwise Finset.univ pr]
  refine Finset.sum_congr rfl ?_
  rintro ⟨w, hw⟩ -
  obtain ⟨σ, hs, rfl⟩ : ∃ σ : E →+* ℂ, σ.comp f = τ ∧ mk σ = w := by
    rcases mk_eq_iff.mp (show mk (w.embedding.comp f) = mk τ from
      (congrArg (comap · f) (mk_embedding w)).trans hw) with h'|h'
    · exact ⟨_, h', mk_embedding w⟩
    · exact ⟨conjugate _, h', by rw [mk_conjugate_eq, mk_embedding]⟩
  have mem (u : {σ : E →+* ℂ // σ.comp f = τ}) :
      u ∈ ({u | pr u = ⟨mk σ, hw⟩} : Finset _) ↔ u.1 = σ ∨ u.1 = conjugate σ := by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Subtype.ext_iff]
    exact eq_comm.trans (mk_eq_iff.trans (or_congr eq_comm eq_comm))
  have hreal : (mk τ).IsReal ↔ (conjugate σ).comp f = τ := by
    change _ ↔ conjugate (σ.comp f) = τ
    rw [hs, isReal_mk_iff, ComplexEmbedding.isReal_iff]
  have hreal' : (mk σ).IsReal ↔ conjugate σ = σ := by
    rw [isReal_mk_iff, ComplexEmbedding.isReal_iff]
  rw [h σ hs]
  split_ifs with hc
  · have hc' := hreal.mp hc.1
    have : ({u | pr u = ⟨mk σ, hw⟩} : Finset _) =
        {⟨σ, hs⟩, ⟨conjugate σ, hc'⟩} := by
      ext u
      rw [mem, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
    have hn := Ne.symm (hreal'.not.mp hc.2)
    rw [this, Finset.sum_insert (by simpa using hn), Finset.sum_singleton]
  · have : ({u | pr u = ⟨mk σ, hw⟩} : Finset _) = {⟨σ, hs⟩} := by
      ext u
      rw [mem, Finset.mem_singleton, Subtype.ext_iff]
      refine ⟨fun hh => hh.elim id (fun hu => ?_), Or.inl⟩
      have hr : (mk τ).IsReal := hreal.mpr (hu ▸ u.property)
      have hr' : (mk σ).IsReal := by_contra fun hn => hc ⟨hr, hn⟩
      exact hu.trans (hreal'.mp hr')
    rw [this, Finset.sum_singleton, add_zero]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ F} {e' : ClosureHom ℚ E}

open Langlands.HasTime

private lemma unitary_locInf [LocCompatible K] (P : Param (ZF K e)) (v) :
    P.Unitary ↔ (P.locInf v).Unitary := by
  obtain ⟨x, hx⟩ := HasTime.exists_pos (G := LocalWeil v.Comp)
  rw [P.unitary_iff (locInf K e v x) (by rw [time_locInf]; exact hx.ne'),
    (P.locInf v).unitary_iff x hx.ne', Param.locInf, Param.roots_comp]

private lemma arch_conjugate (P : Param (ZF K e)) (σ : F →+* ℂ) :
    P.archWeights (conjugate σ) =
      (P.archWeights σ).map fun a => (-a.1, a.2) := by
  rw [Param.archWeights, arch_weights_extension _ _
    (mk σ) ((starRingEnd ℂ).comp (archExtension σ))
    (Complex.isometry_conj.comp (archExtension_isometry σ)) (by
      intro; simp)]
  exact (P.locInf (mk σ)).weights_conj _ (archExtension_isometry σ).continuous

private lemma archExtension_comp (f : F →+* E) (τ : F →+* ℂ) (σ : E →+* ℂ)
    (he : σ.comp f = τ)
    (g : (mk τ).Comp →+* (mk σ).Comp) (hg : Continuous g)
    (hh : ∀ x, g (algebraMap F _ x) = algebraMap E _ (f x)) :
    (archExtension σ).comp g = archExtension τ := by
  ext
  apply Place.comp_ext _ ((archExtension_isometry σ).continuous.comp hg)
    (archExtension_isometry τ).continuous
  intro x
  simp [hh]
  exact DFunLike.congr_fun he _

private lemma archExtension_conjugate (P : Param (ZF K e)) (σ : F →+* ℂ) :
    P.archWeights (conjugate σ) =
      (P.locInf (mk σ)).weights (conjugate (archExtension σ)) := by
  rw [arch_conjugate, Param.archWeights, archWeightsOf]
  exact ((P.locInf _).weights_conj _ (archExtension_isometry σ).continuous).symm

private lemma arch_degree_cases (f : F →+* E)
    (v : InfinitePlace F) (w : InfinitePlace E) (he : w.comap f = v) :
    (absDegree v.Comp = absDegree w.Comp ∧ (v.IsReal ↔ w.IsReal)) ∨
    (absDegree v.Comp = 1 ∧ absDegree w.Comp = 2 ∧ v.IsReal ∧ ¬w.IsReal) := by
  have h : w.IsReal → v.IsReal := by subst v; exact IsReal.comap f
  rw [absDegree_comp, absDegree_comp, mult, mult]
  by_cases hv : v.IsReal <;> by_cases hw : w.IsReal <;> simp [hv, hw]
  exact hv (h hw)

private lemma jtrace_char (P : Param (ZF K e)) (v : InfinitePlace F) (hv : v.IsReal) :
    P.jTrace v = (P.locInf v).char (LocalWeil.j _) := by
  rw [Param.jTrace, jTraceOf, ite_eq_left hv]

private lemma jtrace_zero (P : Param (ZF K e)) (v : InfinitePlace F) (hv : ¬v.IsReal) :
    P.jTrace v = 0 := by
  rw [Param.jTrace, jTraceOf, ite_eq_right hv]

section
variable [LocMackey K]
  (P : Param (ZF K e)) (Q : Param (ZF K e')) (a : MotionArc K e e')

private lemma loc_arc (b : LocalMaps a.f.base) (v : InfinitePlace F) (w : LocalMaps.InfFiber a.f.base v) :
    (P.comp a.map).locInf w.1 = (P.locInf v).comp (b.mapInf v w) := by
  obtain ⟨w, rfl⟩ := w
  exact congrArg (fun R => R.infinite w) (P.locFamily_arc a b)

private lemma loc_ind (b : LocalMaps a.f.base) (v : InfinitePlace F) :
    (Q.ind a.map).locInf v =
      ∑ w : LocalMaps.InfFiber a.f.base v, (Q.locInf w.1).ind (b.mapInf v w) :=
  congrArg (fun R => R.infinite v) (Q.locFamily_ind a b)

private lemma weights_res (σ : E →+* ℂ) :
    (P.comp a.map).archWeights σ = P.archWeights (σ.comp a.f.base) := by
  obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
  let v := mk (σ.comp a.f.base)
  let w : LocalMaps.InfFiber a.f.base v := ⟨mk σ, rfl⟩
  have h := archExtension_comp a.f.base (σ.comp a.f.base) σ rfl _
    (b.cont_inf v w) (b.comm_inf v w)
  unfold Param.archWeights archWeightsOf
  rw [loc_arc P a b v w, LocalMaps.mapInf,
    Param.weights_comp_map _ _ _ _ (archExtension_isometry σ).continuous, h]

private lemma weights_ind (τ : F →+* ℂ) :
    (Q.ind a.map).archWeights τ =
      ∑ σ : {σ : E →+* ℂ // σ.comp a.f.base = τ}, Q.archWeights σ.1 := by
  obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
  rw [Param.archWeights, archWeightsOf, loc_ind Q a b, Param.weights_sum]
  symm
  apply sum_lifting
  intro σ hσ
  let w : LocalMaps.InfFiber a.f.base (mk τ) := ⟨mk σ, congrArg mk hσ⟩
  rw [← archExtension_comp a.f.base τ σ hσ _ (b.cont_inf _ w) (b.comm_inf _ w)]
  rcases arch_degree_cases a.f.base _ (mk σ) w.property with h|h
  · rw [ite_eq_right (fun h' => h'.2 (h.2.mp h'.1)), add_zero]
    exact Param.weights_ind_map_same _ _ _ h.1 _ (archExtension_isometry σ).continuous
  · rw [ite_eq_left h.2.2, archExtension_conjugate]
    exact Param.weights_ind_map_complex _ _ _ h.1 h.2.1 _ (archExtension_isometry σ).continuous

private lemma j_res (w : InfinitePlace E) (hw : w.IsReal) :
    (P.comp a.map).jTrace w = P.jTrace (w.comap a.f.base) := by
  obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
  rcases arch_degree_cases a.f.base _ w rfl with h|h
  · rw [jtrace_char _ _ hw, jtrace_char _ _ (h.2.mpr hw), loc_arc P a b _ ⟨w, rfl⟩,
      Param.char_comp, LocalMaps.mapInf, Param.map_arch_j _ _ h.1]
  · exact (h.2.2.2 hw).elim

private lemma j_ind (v : InfinitePlace F) :
    (Q.ind a.map).jTrace v =
      ∑ w : LocalMaps.InfFiber a.f.base v, Q.jTrace w.1 := by
  by_cases hv : v.IsReal
  · obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
    rw [jtrace_char _ _ hv, loc_ind Q a b, Param.char_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rcases arch_degree_cases a.f.base _ _ w.property with h|h
    · rw [jtrace_char _ _ (h.2.mp hv)]
      exact Param.char_j_ind_map_same _ _ _ h.1
    · rw [jtrace_zero _ _ h.2.2.2]
      exact Param.char_j_ind_map_complex _ _ _ h.1 h.2.1
  · rw [jtrace_zero _ _ hv]
    refine (Finset.sum_eq_zero (fun w _ => jtrace_zero Q w.1 ?_)).symm
    rw [← w.property] at hv
    exact fun hw => hv (IsReal.comap _ hw)

end

variable (K)

/-- Global arch weight rules. -/
theorem archAPI [LocCompatible K] [LocMackey K] : ArchAPI K where
  rules e := {
    card_archWeights := by simp [Param.archWeights, archWeightsOf]
    archWeights_zero := by simp [Param.archWeights, archWeightsOf]
    archWeights_one := by simp [Param.archWeights, archWeightsOf]
    archWeights_add := by simp [Param.archWeights, archWeightsOf]
    archWeights_mul := by simp [Param.archWeights, archWeightsOf, Param.weights_mul]
    archWeights_dual := by simp [Param.archWeights, archWeightsOf, ← Param.dual_comp]
    archWeights_twist := by simp [Param.archWeights, archWeightsOf, Param.locInf_twist]
    archWeights_conj := arch_conjugate
    unitary_iff_arch := by
      intro P σ
      rw [unitary_locInf P (mk σ)]
      exact (P.locInf _).unitary_iff_weights _
    archWeights_res P _ _ _ _ a := weights_res P a
    archWeights_ind P _ _ _ _ a := weights_ind P a
    jTrace_res P _ _ _ _ a := j_res P a
    jTrace_ind P _ _ _ _ a := j_ind P a
  }

omit [HasLoc K] in
theorem adjAPI : AdjAPI K where
  rules _ := {
    ind a P Q := P.homDim_ind_left Q a.paramGoodInd
    ne := by intros _ _ _ _ a P; exact mt (P.ind_eq_zero a.paramGoodInd).mp
    mul P Q R := by rw [Param.homDim_mul_left, mul_comm]
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity
