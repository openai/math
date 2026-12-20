module
public import OAI.NumberTheory.ShaAV.Line.Quadratic
public import OAI.NumberTheory.ShaAV.Line.StandardLine
public import OAI.NumberTheory.ShaAV.Line.Unique
import Mathlib.Tactic.Module

/-!
# Compatibility of rigidified multiplication and addition laws

Each identity is proved by comparing two nowhere vanishing sections in the
same line, normalized at the same origin. No choice of cube structure is needed.
-/

public section

namespace SAV.AV
open PV

variable (X : AV)

/-- Auxiliary scalar functions, prior to choosing polynomials for them. -/
structure RigidLaws where
  n : ℤ → X → ℂ
  p : (X.prod X) → ℂ
  nu (m) : (X.normerLine m).Unit (n m)
  pu : X.paraLine.Unit p
  n0 (m) : n m 0 = 1
  p0 : p (0, 0) = 1

theorem exists_rigidLaws [CubeLaw]
    (hneg : X.cls (X.pull X Neg.neg X.hyper) = X.cls X.hyper) :
    Nonempty (RigidLaws X) := by
  have hn (m) : X.cls (X.normerLine m) = 1 := by
    rw [normerLine, map_div, map_pow, div_eq_one]
    simpa only [pull_id] using! (X.cls_zsmul hneg (Reg.id X.toPV) m).symm
  have hp : (X.prod X).cls X.paraLine = 1 := by
    rw [paraLine, map_div, div_eq_one, map_mul, prod_hyper, map_pow, map_mul, mul_pow]
    exact (X.cls_parallelogram hneg (X.reg_fst X) (X.reg_snd X)).symm
  choose n nu n0 using fun m => Line.exists_unit (hn m) 0
  obtain ⟨p, pu, p0⟩ := Line.exists_unit hp (0, 0)
  exact ⟨⟨n, p, nu, pu, n0, p0⟩⟩

private theorem pull_zero : X.pull X 0 X.hyper = 1 :=
  X.pull_const X 0 X.hyper

private theorem reg_zero_map : X.Reg X 0 := Reg.const _ _ _

namespace RigidLaws

variable {X} (w : RigidLaws X)

theorem para_zero_right (x : X) : w.p (x, 0) = 1 := by
  have h := w.pu.comp ((Reg.id X.toPV).pair X.reg_zero_map)
  refine congrFun (h.unique (Line.Unit.one _) X.irred ?_ (x := 0) w.p0) x
  rw [X.pull_paraLine (Reg.id _) X.reg_zero_map,
    pull_zero, one_pow, mul_one, add_zero, sub_zero, pow_two, div_self']

theorem para_zero_left (y : X) : w.p (0, y) = w.n (-1) y := by
  have h := w.pu.comp (X.reg_zero_map.pair (Reg.id X.toPV))
  refine congrFun (h.unique (w.nu (-1)) X.irred ?_ (x := 0)
    (w.p0.trans (w.n0 _).symm)) y
  rw [X.pull_paraLine X.reg_zero_map (Reg.id _), pull_zero, one_pow, one_mul,
    zero_add, zero_sub, pull_id, pow_two, mul_div_mul_left_eq_div]
  simp only [normerLine, Int.natAbs_neg, Int.natAbs_one, one_pow, pow_one, neg_one_smul]
  rfl

theorem para_self (x : X) : w.p (x, x) = w.n 2 x := by
  have h := w.pu.comp ((Reg.id X.toPV).pair (Reg.id X.toPV))
  refine congrFun (h.unique (w.nu 2) X.irred ?_ (x := 0)
    (w.p0.trans (w.n0 _).symm)) x
  rw [X.pull_paraLine (Reg.id _) (Reg.id _), pull_id, sub_self, pull_zero,
    mul_one, ← pow_add, normerLine]
  simp only [two_smul]
  rfl

theorem normer_mul (m n : ℤ) (x : X) :
    w.n (m * n) x = w.n m (n • x) * w.n n x ^ (m.natAbs ^ 2) := by
  have h := ((w.nu m).comp (X.reg_zsmul n)).mul ((w.nu n).pow (m.natAbs ^ 2))
  refine congrFun ((w.nu (m * n)).unique h X.irred ?_ (x := 0) ?_) x
  · rw [X.pull_normerLine (X.reg_zsmul n), normerLine, normerLine,
      show m • (fun x : X => n • x) = (fun x => (m*n) • x)
        from funext (fun x => (mul_smul m n x).symm),
      Int.natAbs_mul, mul_pow, pow_mul', div_pow]
    rw [mul_comm (_ / _), div_mul_div_cancel]
  · simp [w.n0]

private theorem compat_aux {G : Type} [CommGroup G]
    (a b ab d u v uv e : G) (k : ℕ) :
    (u ^ 2 * v ^ 2 / (uv * e) * (a ^ k / u) ^ 2 * (b ^ k / v) ^ 2) =
      ((a * b)^2 / (ab * d)) ^ k * (ab ^ k / uv) * (d ^ k / e) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_pow, ofMul_div]
  module

theorem para_zsmul (hirr : (X.prod X).Irred) (n : ℤ) (x y : X) :
    w.p (n • x, n • y) * w.n n x ^ 2 * w.n n y ^ 2 =
      w.p (x, y) ^ (n.natAbs ^ 2) * w.n n (x + y) * w.n n (x - y) := by
  have hx := X.reg_fst X
  have hy := X.reg_snd X
  have h := w.pu.comp ((hx.zsmul n).pair (hy.zsmul n))
  have h₁ := (h.mul (((w.nu n).comp hx).pow 2)).mul (((w.nu n).comp hy).pow 2)
  have h₂ := ((w.pu.pow (n.natAbs ^ 2)).mul ((w.nu n).comp (hx.add hy))).mul
    ((w.nu n).comp (hx.sub hy))
  refine congrFun (h₁.unique h₂ hirr ?_ (x := (0, 0)) ?_) (x, y)
  · rw [X.pull_paraLine (hx.zsmul n) (hy.zsmul n), X.pull_normerLine hx,
      X.pull_normerLine hy, X.pull_normerLine (hx.add hy), X.pull_normerLine (hx.sub hy),
      paraLine, prod_hyper, ← smul_add, ← smul_sub]
    exact compat_aux ..
  · simp [w.n0, w.p0]

end RigidLaws

end SAV.AV
