module

public import OAI.NumberTheory.Langlands.NFlag.Inflate
public import OAI.NumberTheory.Langlands.Port.Apart
public import OAI.NumberTheory.Langlands.NFlag.Cube

import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Tails for port cubes -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Port

open CategoryTheory.Langlands

open scoped Ac
open NFlag

variable {A : Ac} [Tensor A] [Abel A]
  {W X Y : A} {p : Port X W} {q : Port Y W}

section
variable [TensorExact A]

theorem Apart.preserve (h : Apart p q) (U : Sb X) (g : Mor Y Y) :
    (q.insert g).push (p.sub U) ≤ p.sub U := by
  obtain ⟨a,rfl,rfl⟩ := h
  rw [insert_trans, insert_inr, sub_trans, ← sub_push, sub_inl, ← Sb.tensor_top,
    Sb.push_tensor, show (aid X).push U = U by simp]
  exact a.sub_mono (Sb.tensor_mono le_rfl le_top)

theorem Apart.loss {n : ℕ} (h : Apart p q) (F : NFlag n (Sb X)) (g : Mor Y Y) :
    Loss (q.insert g) (F.inflate p) (F.inflate p) 0 := fun _ =>
  Mor.sends_iff_push.mpr (h.preserve ..)

theorem Apart.loss_array {n : ℕ} (h : Apart p q)
    {I : Type*} [Finite I] (F : NFlag n (Sb (copies I X))) (g : Mor Y Y) :
    Loss (bipro.map (fun _ => q.insert g)) (F.inflate (p.array I)) (F.inflate (p.array I)) 0 := by
  simpa [insert_trans] using (h.symm.array I).symm.loss F g
end

variable [Measured A] [TensorMeasured A]

theorem mass_scale (p : Port X W) :
    ∃ c, 0 ≤ c ∧ ∀ U, mass (p.sub U) = c * mass U := by
  cases p with | mk P e =>
  refine ⟨len A P, (len A).nonneg _, fun U => ?_⟩
  rw [sub_mk, mass_sb, (len A).sb_push_monic e.hom_monic, (tRight_scales _).sb_mul, mass_sb]

private theorem mass_tensor (U : Sb X) (V : Sb Y) :
    mass (U.tensor V) = mass U * mass V :=
  calc
    _ = _ := mass_sb _
    _ = len A _ := (len A).rk_monic (U.incl_monic.tensor V.incl_monic)
    _ = _ := by rw [len_tObj, mass_sb, mass_sb]; rfl

theorem Apart.independent (h : Apart p q) (hx : 0 < len A X) (U : Sb X) (V : Sb Y) :
    mass (p.sub U ⊓ q.sub V) = mass U / len A X * mass (q.sub V) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨c,-,s⟩ := a.mass_scale
  rw [sub_trans, sub_trans, ← sub_inf, s, s, sub_inl, sub_inr, ← Sb.tensor_eq_inf,
    mass_tensor, ← Sb.top_tensor, mass_tensor, mass_sb_top]
  field_simp

theorem mass_scale_pos (p : Port X W) (hw : 0 < len A W) :
    ∃ c, 0 < c ∧ len A W = c * len A X ∧ ∀ U, mass (p.sub U) = c * mass U := by
  obtain ⟨c,-,s⟩ := p.mass_scale
  have e : len A W = c * len A X := by simpa using s ⊤
  exact ⟨c,pos_of_mul_pos_left (e ▸ hw) ((len A).nonneg _),e,s⟩

def Apart.tail (h : Apart p q) (hx : 0 < len A X) (U : Sb X) :
    Cube.Tail (p.sub U) (mass U / len A X) where
  has := fun Z => ∃ V, q.sub V = Z
  top := ⟨_, q.sub_top⟩
  bot := ⟨_, q.sub_bot⟩
  sup := by rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, q.sub_sup ..⟩
  inf := by rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, q.sub_inf ..⟩
  measure := by rintro _ ⟨_,rfl⟩; exact h.independent hx U _

def axis {I : Type*} [Fintype I] (v : I → Port X W) (i : I)
    (h : Apart (v i) q) (g : ∀ j, j ≠ i → Through (v j) q)
    (hx : 0 < len A X) (U : Sb X) :
    Cube.Axis (fun j => (v j).sub U) (mass U / len A X) i where
  toTail := h.tail hx U
  other j hj := by
    obtain ⟨a,ha⟩ := g j hj
    exact ⟨a.sub U, by rw [← sub_trans, ha]⟩

end OAI.NumberTheory.Langlands.Port
