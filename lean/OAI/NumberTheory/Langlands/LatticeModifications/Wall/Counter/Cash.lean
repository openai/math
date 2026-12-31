module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
# Changing currencies at a counter

Push a script in one priced horizontal direction through a realization
of that direction of size ≤ `M` in other horizontal coordinates.
No rationality, no positivity of the change of basis required.
-/
namespace Counter

open AG Lab

variable {R : Roster} {S : Shape R} {τ : Type}


abbrev currencies (P : Counter S Unit) (L : (τ → ℝ) →ₗ[ℝ] EPicR P.M.special.gd) :
    Counter S τ := ⟨P.O,P.M,L⟩

structure Cash (P : Counter S Unit) (τ : Type) (M : ℝ) where
  L : (τ → ℝ) →ₗ[ℝ] EPicR P.M.special.gd
  rich : (P.currencies L).Healthy
  good : P.Healthy
  y : τ → ℝ
  size : ∀ a, |y a| ≤ M
  change_eq : L y = P.L 1

namespace Cash
variable {P : Counter S Unit} {M : ℝ} (f : Cash P τ M)

abbrev dst := P.currencies f.L

def vec : (P.ι → ℝ) →ₗ[ℝ] (f.dst.ι → ℝ) :=
  f.dst.paint.comp ((((LinearMap.proj ()).comp P.width).smulRight f.y).prod P.fee)

lemma width_vec (x) : f.dst.width (f.vec x) = P.width x () • f.y := rfl

lemma fee_vec (x) : f.dst.fee (f.vec x) = P.fee x := f.dst.fee_paint f.rich.full _

lemma H_vec (x) : f.dst.H (f.vec x) = P.H x := by
  rw [H_apply,H_apply,f.width_vec,f.fee_vec]
  change f.L _ - _ = _
  rw [map_smul,f.change_eq,← map_smul]
  congr 2
  exact (funext fun _ => mul_one _)

variable [Finite τ]

def hom : P.desk.Hom f.dst.desk where
  route := .ofReal f.vec
  depth := AddMonoidHom.id _
  top := Collapse.Dom.refl _
  v d := by
    change f.dst.desk.v d = f.vec (P.desk.v d)
    exact f.dst.label_ext f.rich.full
      (by erw [width_v,f.width_vec,width_v,Pi.zero_apply,zero_smul])
      (by erw [fee_v,f.fee_vec,fee_v]; rfl)
  apart h := h
  triv {d x} h := by
    rw [desk_trivial]
    change f.dst.Triv _ (f.dst.H (f.vec x))
    rw [f.H_vec]
    change P.Triv (P.costs.eCost d) _
    exact desk_trivial.mp h

include f in
omit [Finite τ] in
lemma le_width {x} (h : P.cone.Le x (P.hor 1)) : P.width x () ≤ 1 := by
  have z := (f.good.nn.mp h).1
  rw [map_sub,width_hor,sub_nonneg] at z
  exact z ()

lemma le {x} (h : P.cone.Le x (P.hor 1)) (b : |P.width x ()| ≤ 1) :
    f.dst.cone.Le (f.vec x) (max M 1 • f.dst.hor 1) := by
  apply f.rich.nn.mpr
  have g := f.good.nn.mp h
  refine ⟨?_,?_,?_⟩
  · rw [map_sub,map_smul,width_hor,f.width_vec,sub_nonneg]
    intro a
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,smul_eq_mul,mul_one]
    calc
      _ ≤ |P.width x ()| * |f.y a| := by rw [← abs_mul]; apply le_abs_self
      _ ≤ 1 * max M 1 := mul_le_mul b ((f.size a).trans (le_max_left ..)) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · simpa [f.fee_vec] using g.2.1
  · have a : 0 ≤ max M 1 • (1 : τ → ℝ) - f.y := by
      rw [sub_nonneg]
      intro a
      simpa using ((le_abs_self _).trans (f.size a)).trans (le_max_left M 1)
    rw [map_sub,map_smul,H_hor,f.H_vec]
    convert f.dst.M.special.gd.weak.add_mem (f.rich.weak a) g.2.2 using 1
    rw [map_sub,map_smul,map_sub,H_hor]
    change max M 1 • f.L 1 - P.H x = max M 1 • f.L 1 - f.L f.y + _
    rw [f.change_eq]
    abel

lemma fits {x} (h : P.cone.Fits x (P.hor 1)) :
    f.dst.cone.Fits (f.vec x) (max M 1 • f.dst.hor 1) := by
  have b : |P.width x ()| ≤ 1 :=
    abs_le.mpr ⟨by simpa [neg_le] using f.le_width h.neg_le, f.le_width h.le⟩
  exact ⟨f.le h.le b, by rw [← map_neg]; exact f.le h.neg_le (by simpa)⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma cheap {s t r} (h : P.dir.Cheap s t r (P.dir.old.vec 1)) :
    f.dst.dir.Cheap (f.hom.script s) t ((max M 1)⁻¹ * r) (f.dst.dir.old.vec 1) := by
  rw [dir_old_vec] at *
  have p : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  obtain ⟨a,b,c,d,e⟩ := h.budget
  have j : f.dst.dir.Cheap (f.hom.script s) t r (max M 1 • f.dst.hor 1) := by
    refine ⟨f.hom.sound h.sound,h.pos,
      (f.rich.nn.mpr (f.rich.hor_silver (fun _ => zero_le_one))).smul p.le,
      a,f.vec '' b, f.hom.budget c (fun _ h => h) (fun _ h => ⟨_,h,rfl⟩), ?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      rw [← map_smul]
      exact f.fits (d x hx)
    · intro x hx
      have eq : f.dst.dir.desk.v x = f.vec (P.desk.v x) := f.hom.v x
      rw [eq,← map_smul]
      apply f.le (e x hx)
      change |P.width (r • P.desk.v x) ()| ≤ 1
      simp
  simpa only [inv_smul_smul₀ p.ne'] using j.smul (inv_pos.mpr p)

end Cash
end Counter
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
