module
public import OAI.NumberTheory.ShaAV.Line.CubeLaw
public import OAI.NumberTheory.ShaAV.AV.Group

/-!
# The theorem of the cube for abelian varieties

For any line bundle on A, the deviation from additivity gives a bi-additive
class on S-valued points, with values in Pic(S). This follows immediately
from the geometric cube theorem.
-/

@[expose] public section
noncomputable section

namespace SAV.AV
open PV

variable (X : AV) (L : X.Line)

/-- The line measuring additivity of L at a pair of S-valued points.
Its class is bi-additive. -/
def poinc (S : PV) (x y : S → X) : S.Line :=
  S.pull X (x + y) L / (S.pull X x L * S.pull X y L)

theorem poinc_comm (S : PV) (x y : S → X) :
    X.poinc L S x y = X.poinc L S y x := by
  rw [poinc, poinc, add_comm, mul_comm]

@[simp]
theorem poinc_zero (S : PV) (x : S → X) : X.poinc L S x 0 = 1 := by
  rw [poinc, add_zero, show S.pull X 0 L = 1 from S.pull_const X 0 L,
      mul_one, div_self']

@[simp]
theorem poinc_zero_left (S : PV) (x : S → X) : X.poinc L S 0 x = 1 :=
  (X.poinc_comm L _ _ _).trans (X.poinc_zero L _ _)

variable {S T : PV} {x y z : S → X} {f : T → S}

theorem pull_poinc (hx : S.Reg X x) (hy : S.Reg X y) (hf : T.Reg S f) :
    T.pull S f (X.poinc L S x y) = X.poinc L T (x ∘ f) (y ∘ f) := by
  rw [poinc, map_div, map_mul, ← pull_comp (hx.add hy) hf,
    ← pull_comp hx hf, ← pull_comp hy hf]
  rfl

private def defect (S : PV) (x y z : S → X) : S.Line :=
  X.poinc L S x (y + z) / (X.poinc L S x y * X.poinc L S x z)

private theorem pull_defect (hx : S.Reg X x) (hy : S.Reg X y) (hz : S.Reg X z)
    (hf : T.Reg S f) :
    T.pull S f (X.defect L S x y z) = X.defect L T (x ∘ f) (y ∘ f) (z ∘ f) := by
  rw [defect, map_div, map_mul, X.pull_poinc L hx (hy.add hz) hf,
    X.pull_poinc L hx hy hf, X.pull_poinc L hx hz hf]
  rfl

private def universalDefect : (X.prod (X.prod X)).Line :=
  X.defect L _ Prod.fst (fun p => p.2.1) (fun p => p.2.2)

private theorem pull_universalDefect (hx : S.Reg X x) (hy : S.Reg X y)
    (hz : S.Reg X z) :
    S.pull (X.prod (X.prod X)) (fun s => (x s, y s, z s)) (X.universalDefect L) =
      X.defect L S x y z :=
  let h := X.reg_snd (X.prod X)
  X.pull_defect L (X.reg_fst _) h.fst h.snd (hx.pair (hy.pair hz))

variable [CubeLaw]

private theorem universalDefect_trivial :
    (X.prod (X.prod X)).cls (X.universalDefect L) = 1 := by
  have h : (X.prod X).Reg X 0 := Reg.const _ _ _
  have p := X.reg_fst X
  have q := X.reg_snd X
  apply cube _ X.irred X.irred X.irred 0 0 0
  · erw [X.pull_universalDefect L h p q]; simp [defect]
  · erw [X.pull_universalDefect L p h q]; simp [defect]
  · erw [X.pull_universalDefect L p q h]; simp [defect]

theorem cls_poinc_add (hx : S.Reg X x) (hy : S.Reg X y) (hz : S.Reg X z) :
    S.cls (X.poinc L S x (y + z)) =
      S.cls (X.poinc L S x y) * S.cls (X.poinc L S x z) := by
  have h := cls_pull_one (X.universalDefect_trivial L) (hx.pair (hy.pair hz))
  rwa [X.pull_universalDefect L hx hy hz, defect, map_div, map_mul, div_eq_one] at h

theorem cls_poinc_neg (hx : S.Reg X x) (hy : S.Reg X y) :
    S.cls (X.poinc L S x (-y)) = (S.cls (X.poinc L S x y))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← X.cls_poinc_add L hx hy.neg hy,
      neg_add_cancel, poinc_zero, map_one]

theorem cls_poinc_nsmul (hx : S.Reg X x) (hy : S.Reg X y) (n : ℕ) :
    S.cls (X.poinc L S x (n • y)) = S.cls (X.poinc L S x y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, X.cls_poinc_add L hx (hy.nsmul n) hy, ih, pow_succ]

end SAV.AV
