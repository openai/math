module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Whole
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Vivid
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.TranslatesCoefficient
import OAI.NumberTheory.Langlands.TranslatesOps
import OAI.NumberTheory.Langlands.TranslatesScalar

/-!
# Whole-group case: translation stability from simultaneous density
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {p : ℕ} [Fact p.Prime]

variable {ι : Type} [Fintype ι]
  (X : ι → FRep (QpBar p) (AbsGal F)) (w : ι → Cp p)

open Module Submodule

private abbrev V := ∀ i, Module.End (QpBar p) (X i)
private def diag (g : AbsGal F) : V X := fun i => (X i).ρ g

private def form : V X →ₗ[QpBar p] Cp p where
  toFun a := ∑ i, w i * algebraMap (QpBar p) (Cp p) (LinearMap.trace (QpBar p) _ (a i))
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply,map_smul]
    simp [Algebra.smul_def,mul_left_comm,Finset.mul_sum]

omit [NumberField F] in
private theorem factors {r} (hr : r ∈ translateSpan (mix X w)) :
    ∃ l : V X →ₗ[QpBar p] Cp p, r = l ∘ diag X := by
  induction hr using span_induction with
  | mem _ hm =>
    obtain ⟨g,rfl⟩ := hm
    refine ⟨(form X w).comp (LinearMap.mulRight _ (diag X g)), ?_⟩
    funext x
    change mix X w (x*g) = _
    rw [mix]; simp_rw [FRep.char,map_mul]; rfl
  | zero => exact ⟨0,rfl⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨l,rfl⟩ := ih
    obtain ⟨m,rfl⟩ := jh
    exact ⟨l+m,rfl⟩
  | smul a _ _ ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨a • l,rfl⟩

namespace Whole
variable {X w} (h : Whole X w)
include h

private theorem detect (J : OpenSubgroup (AbsGal F)) (l : V X →ₗ[QpBar p] Cp p)
    (hl : ∀ g ∈ J, l (diag X g) = 0) (a) : l a = 0 := by
  have sp : span (QpBar p) (Set.range (fun g : J => diag X g)) = ⊤ :=
    FRep.span_range_simple _ (h.simple J) (h.distinct J)
  have le : ⊤ ≤ LinearMap.ker l := by
    rw [←sp,span_le]
    rintro _ ⟨g,rfl⟩
    exact hl g g.property
  exact le mem_top

theorem ne [Nonempty ι] : mix X w ≠ 0 := by
  classical
  intro z
  let i : ι := Classical.ofNonempty
  have e := h.detect ⊤ (form X w) (fun g _ => congrFun z g)
    (Pi.single i 1)
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk] at e
  rw [Finset.sum_eq_single i, Pi.single_eq_same, LinearMap.trace_one] at e
  · have t : 0 < Module.finrank (QpBar p) (X i) := (h.simple ⊤ i).dim_pos
    exact mul_ne_zero (h.nonzero i) ((map_ne_zero _).mpr (Nat.cast_ne_zero.mpr t.ne')) e
  · intro j _ ji
    simp [ji]
  · simp

theorem vivid : Vivid ⊤ (mix X w) where
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_algebraMap _ _).comp (h.continuous i).continuous_char)
  finite := by
    have e : mix X w = ∑ i, w i • (algebraMap _ (Cp p) ∘ (X i).char) := by
      ext; simp [mix]
    rw [e]
    exact FiniteTranslates.sum (fun i _ => ((X i).finiteTranslates_char.map _).smul _)
  central x g := by simp [mix,FRep.char_conj]
  unram := by
    filter_upwards [eventually_all.mpr h.finite] with v hv g hg y
    apply Finset.sum_congr rfl
    intro i _
    have e : (X i).ρ (v.loc.galMap g) = 1 := hv i g hg
    rw [FRep.char,map_mul,e,one_mul]; rfl
  stable J _ r hr := by
    obtain ⟨l,rfl⟩ := factors X w hr
    exact fun hl _ _ => h.detect J l hl _

end Whole

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
