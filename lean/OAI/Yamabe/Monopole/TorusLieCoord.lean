module
public import OAI.Yamabe.Monopole.CharacterIdentities
public import OAI.Yamabe.Monopole.GaugeFactors
public import OAI.Yamabe.Monopole.QuaternionAd

namespace OAI

/-!
# Lie algebra coordinates adapted to diagonal subgroup
-/
@[expose] public noncomputable section
namespace Yamabe.Monopole

open Complex (I)
open scoped ComplexConjugate InnerProductSpace

namespace ImaginaryQuaternion

/-- Neutral, raising, lowering coordinates. -/
def root (h : Fin 3) : ImaginaryQuaternion →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ![(v 0 : ℂ),
      (v 1 - I * v 2) / Real.sqrt 2, (v 1 + I * v 2) / Real.sqrt 2] h
    map_add' := by intros; fin_cases h <;> simp <;> ring
    map_smul' := by intros; fin_cases h <;> simp [Complex.real_smul] <;> ring
  }

variable (v w : ImaginaryQuaternion)

theorem root_zero : root 0 v = v 0 := rfl
theorem root_one : root 1 v = (v 1 - I * v 2) / Real.sqrt 2 := rfl
theorem root_two : root 2 v = (v 1 + I * v 2) / Real.sqrt 2 := rfl

theorem root_two_eq : root 2 v = conj (root 1 v) := by simp [root_one, root_two]

theorem root_flip (h : Fin 3) : root (-h) v = conj (root h v) := by
  fin_cases h
  · exact (Complex.conj_ofReal _).symm
  · exact root_two_eq v
  · change root 1 v = conj (root 2 v)
    rw [root_two_eq, starRingEnd_self_apply]

theorem inner_root :
    ∑ h, ⟪root h v, root h w⟫_ℂ = ⟪v,w⟫_ℝ := by
  rw [inner_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [root_zero, root_one, root_two]
  field_simp
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
  rw [h]
  linear_combination -2 * (v 2 : ℂ) * w 2 * Complex.I_sq

theorem root_one_zero :
    root 1 v = 0 ↔ v 1 = 0 ∧ v 2 = 0 := by
  rw [root_one, div_eq_zero_iff]
  simp [Complex.ext_iff]

open Sp1

theorem root_one_qb :
    root 1 v = - I * qb (quat v) / Real.sqrt 2 := by
  rw [root_one]
  congr 1; apply Complex.ext <;> simp

theorem root_zero_ad_diag (z : Circle) : root 0 (ad (diag z) v) = root 0 v := by
  have e : qa (quat (ad (diag z) v)) = qa (quat v) := by
    rw [quat_ad, qa_mul, qa_mul, qa_star, qb_star,
      qa_coe, qb_coe, a_diag, b_diag]
    simp only [zero_mul, sub_zero, neg_zero, map_zero, mul_zero]
    rw [mul_comm _ (qa _), mul_assoc, Complex.mul_conj]
    simp
  have := congrArg Complex.im e
  simp only [qa_im, quat_imI] at this
  simp [root_zero, this]

theorem root_one_ad_diag (z : Circle) :
    root 1 (ad (diag z) v) = (z : ℂ) ^ 2 * root 1 v := by
  rw [root_one_qb, root_one_qb, quat_ad, qb_mul, qb_mul, qa_star, qb_star,
    qa_coe, qb_coe, a_diag, b_diag, starRingEnd_self_apply]
  ring

theorem root_ad_diag (z : Circle) (h) :
    root h (ad (diag z) v) = (z : ℂ) ^ (![0,2,-2] h : ℤ) * root h v := by
  fin_cases h
  · simpa using root_zero_ad_diag v z
  · simpa [zpow_ofNat] using root_one_ad_diag v z
  · change root 2 _ = (z : ℂ)^(-2:ℤ) * root 2 _
    rw [root_two_eq, root_two_eq, root_one_ad_diag]
    rw [map_mul, map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg, zpow_ofNat, inv_pow]

end ImaginaryQuaternion

namespace GaugeAlgebra

/-- Root coordinates, last component the circle. -/
def root : Axis → GaugeAlgebra →L[ℝ] ℂ
  | .inl (i,h) => ImaginaryQuaternion.root h ∘L pr i
  | .inr _ => Complex.ofRealCLM ∘L last

theorem root_inl (i h) (x : GaugeAlgebra) : root (.inl (i,h)) x = ImaginaryQuaternion.root h
    (pr i x) := rfl
theorem root_inr (u : Unit) (x : GaugeAlgebra) : root (.inr u) x = last x := rfl

theorem inner_root (x y : GaugeAlgebra) :
    ∑ a, ⟪root a x, root a y⟫_ℂ = ⟪x,y⟫_ℝ := by
  rw [inner_factors, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [root_inl, ImaginaryQuaternion.inner_root]
  simp [root_inr, mul_comm]

theorem root_ext {x y : GaugeAlgebra} (h : ∀ a, root a x = root a y) : x = y := by
  apply ext_inner_right ℝ
  intro z
  rw [← Complex.ofReal_inj, ← inner_root, ← inner_root]
  simp only [h]

theorem root_flip (a : Axis) (x : GaugeAlgebra) : root a.flip x = conj (root a x) := by
  rcases a with ⟨i,h⟩|⟨⟩
  · exact ImaginaryQuaternion.root_flip _ _
  · exact (Complex.conj_ofReal _).symm

theorem root_node (a : Axis) (i) (x : GaugeAlgebra) :
    root a (node i x) = if a.node = i then root a x else 0 := by
  rcases a with ⟨j,h⟩|⟨⟩
  · by_cases e : some j = i <;> simp [root_inl, Axis.node_inl, pr_node, e]
  · cases i <;> simp [root_inr]

theorem root_ad_aux (d : DiagonalTorus) (x y : GaugeAlgebra)
    (hp : ∀ i, pr i y = Sp1.ad (Sp1.diag (d i.castSucc)) (pr i x))
    (hl : last y = last x) (a : Axis) :
    root a y = (a.char d : ℂ) * root a x := by
  rcases a with ⟨j,h⟩|⟨⟩
  · rw [Axis.char_inl, Circle.coe_zpow, root_inl, root_inl, hp, ImaginaryQuaternion.root_ad_diag]
  · rename_i u; cases u; simp [root_inr, Axis.char_inr, hl]

end GaugeAlgebra

namespace TorusAngles

/-- Diagonal inclusion of Lie algebras (without 2π). -/
def lie : TorusAngles →L[ℝ] GaugeAlgebra :=
  LinearMap.toContinuousLinearMap {
    toFun t := GaugeAlgebra.mk (fun i => t i.castSucc • ImaginaryQuaternion.Z) (t 3)
    map_add' := by intros; apply GaugeAlgebra.ext_pr <;> simp [add_smul]
    map_smul' := by intros; apply GaugeAlgebra.ext_pr <;> simp [smul_smul]
  }

@[simp] theorem pr_lie (t : TorusAngles) (i) :
    GaugeAlgebra.pr i (lie t) = t i.castSucc • ImaginaryQuaternion.Z := rfl

@[simp] theorem last_lie (t : TorusAngles) : GaugeAlgebra.last (lie t) = t 3 := rfl

@[simp] theorem lie_inl (t : TorusAngles) (i h) :
    lie t (.inl (i,h)) = if h = 0 then t i.castSucc else 0 := by
  rw [← GaugeAlgebra.pr_apply, pr_lie]
  simp [ImaginaryQuaternion.Z]

@[simp] theorem lie_inr (t : TorusAngles) : lie t (.inr ()) = t 3 := rfl

theorem lie_injective : Function.Injective lie := by
  intro t u he
  funext i
  refine Fin.lastCases (congrArg GaugeAlgebra.last he) ?_ i
  intro j
  simpa using congrArg (GaugeAlgebra.coord (.inl (j,0))) he

end TorusAngles

variable {s s' : Finset (Fin 3)} {x : GaugeAlgebra}

/-- Lie algebra unrestricted on factors in s; diagonal elsewhere. -/
def CentralizerAlgebra (s : Finset (Fin 3)) : Submodule ℝ GaugeAlgebra where
  carrier := {x | ∀ i ∉ s, ∀ h, h ≠ 0 → x (.inl (i,h)) = 0}
  zero_mem' := by simp
  add_mem' hx hy i hi h hh := by simp [hx i hi h hh, hy i hi h hh]
  smul_mem' r _ hx i hi h hh := by simp [hx i hi h hh]

theorem mem_CenLie :
    x ∈ CentralizerAlgebra s ↔ ∀ i ∉ s, ∀ h, h ≠ 0 → x (.inl (i,h)) = 0 := Iff.rfl

theorem TorusAngles.lie_mem (t : TorusAngles) (s) : TorusAngles.lie t ∈ CentralizerAlgebra s :=
  fun _ _ _ hh => by simp [hh]

namespace CentralizerAlgebra

theorem mono (h : s ⊆ s') : CentralizerAlgebra s ≤ CentralizerAlgebra s' :=
  fun _ hx i hi => hx i (fun e => hi (h e))

theorem univ : CentralizerAlgebra Finset.univ = ⊤ := by
  apply top_unique; intro x _; simp [mem_CenLie]

theorem empty : CentralizerAlgebra ∅ = TorusAngles.lie.range := by
  apply le_antisymm
  · intro x hx
    let t : TorusAngles := Fin.snoc (fun i => x (.inl (i,0))) (GaugeAlgebra.last x)
    have p (i) : t (Fin.castSucc i) = x (.inl (i,0)) := Fin.snoc_castSucc ..
    refine ⟨t, ?_⟩
    change TorusAngles.lie t = x
    ext a; rcases a with ⟨i,h⟩ | _
    · rw [TorusAngles.lie_inl]
      split
      · subst h; exact p i
      · exact (hx i (by simp) h ‹_›).symm
    · exact show t 3 = GaugeAlgebra.last x from Fin.snoc_last ..
  · rintro _ ⟨_,rfl⟩; apply TorusAngles.lie_mem

theorem mem_root :
    x ∈ CentralizerAlgebra s ↔ ∀ i ∉ s, ∀ h, h ≠ 0 → GaugeAlgebra.root (.inl (i,h)) x = 0 := by
  rw [mem_CenLie]
  simp only [GaugeAlgebra.root_inl, ← GaugeAlgebra.pr_apply]
  apply forall_congr'; intro i
  apply forall_congr'; intro _
  generalize GaugeAlgebra.pr i x = v
  constructor
  · intro H
    have e : ImaginaryQuaternion.root 1 v = 0 :=
      (ImaginaryQuaternion.root_one_zero _).mpr ⟨H 1 (by decide),H 2 (by decide)⟩
    intro h hh; fin_cases h
    · contradiction
    · exact e
    · change ImaginaryQuaternion.root 2 _ = _; rw [ImaginaryQuaternion.root_two_eq, e, map_zero]
  · intro H
    rcases (ImaginaryQuaternion.root_one_zero _).mp (H 1 (by decide)) with ⟨h₁,h₂⟩
    intro h hh; fin_cases h
    · contradiction
    · exact h₁
    · exact h₂

theorem mem_roots (t : TorusAngles) :
    x ∈ CentralizerAlgebra t.roots ↔ ∀ a : Axis, a.char t.diag ≠ 1 → GaugeAlgebra.root a x = 0 := by
  rw [mem_root]
  constructor
  · intro H a
    cases a with
    | inl p =>
      rcases p with ⟨i,h⟩
      rw [Ne, Axis.char_diag_inl_eq_one, not_or]
      exact fun e => H i e.2 h e.1
    | inr u => cases u; simp [Axis.char_inr]
  · exact fun H i hi h hh => H _ (by rw [Ne, Axis.char_diag_inl_eq_one]; exact not_or.mpr ⟨hh,hi⟩)

theorem fixed_iff (t : TorusAngles) (f : GaugeAlgebra → GaugeAlgebra)
    (hf : ∀ a : Axis, GaugeAlgebra.root a (f x) = (a.char t.diag : ℂ) * GaugeAlgebra.root a x) :
    f x = x ↔ x ∈ CentralizerAlgebra t.roots := by
  rw [mem_roots]
  constructor
  · intro h a ha
    by_contra hn
    apply ha
    apply Circle.ext
    apply mul_right_cancel₀ hn
    rw [← hf, h, Circle.coe_one, one_mul]
  · intro h
    apply GaugeAlgebra.root_ext; intro a
    rw [hf]
    by_cases e : a.char t.diag = 1
    · rw [e, Circle.coe_one, one_mul]
    · rw [h a e, mul_zero]

end CentralizerAlgebra

end Yamabe.Monopole

end

end OAI
