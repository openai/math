module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PeakAction
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import Mathlib.Tactic.Linarith

/-!
# Joint-kernel law for peak actions

We have the limit value of lengths of kernels, and of all objects we get from these by acting,
from splitting at peaks. Now an estimate on ranks of a joint test gives the joint kernel law.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

variable {C : Ac.{0}} [Abel C]

private theorem estimate {D : Ac} (l : Length C ℝ) (F : AF D C) {X Y Z : D} {A B : C}
    (f : Mor X Y) (g : Mor X Z)
    (u : Mor A (F X)) (v : Mor B (F Z)) (t : Mor A B)
    (hu : u ≫ₐ F.map f = 0) (hv : u ≫ₐ F.map g = t ≫ₐ v) :
    l.rk (F.map f) + (l.rk t + l.rk v - l B) ≤ l.rk (F.map (bip.lift f g)) ∧
      l.rk (F.map (bip.lift f g)) ≤ l.rk t + l (F X) - l.rk u := by
  let m := F.map (bip.lift f g)
  let p : Mor (F (bip Y Z)) (F Y) := F.map bip.fst
  let q : Mor (F (bip Y Z)) (F Z) := F.map bip.snd
  have hm : m ≫ₐ p = F.map f := by rw [← bip.lift_fst f g, F.map_seq]
  have hm' : m ≫ₐ q = F.map g := by rw [← bip.lift_snd f g, F.map_seq]
  constructor
  · rw [← hm, ← l.rk_seq_add m p]
    apply add_le_add le_rfl
    refine (sub_le_iff_le_add.mpr (l.le_rk_seq_add t v)).trans ?_
    rw [← hv, ← hm', ← Mor.seq_assoc]
    refine (l.rk_seq_le_left ..).trans (l.sb_mono (le_inf (u.range_seq_le m)
      (Mor.range_le_ker_iff.mpr ?_)))
    rw [Mor.seq_assoc, hm, hu]
  · apply le_sub_iff_add_le.mpr
    rw [add_comm]
    refine (l.le_rk_seq_add u m).trans (add_le_add ?_ le_rfl)
    simp only [m, bip.lift, F.map_add, F.map_seq, Mor.seq_add, ← Mor.seq_assoc, hu, Mor.zero_seq,
      zero_add, hv]
    rw [Mor.seq_assoc]
    exact l.rk_seq_le_left ..

namespace PeakAction

open ArithmeticIntersections Arith Point Filter Topology

variable {R : Arith} {S : ActionA C R.C} {X X' Y Y' : R.C}

-- `axis` comparison from the kernel in the first direction.
variable (S)

private def K (M : C) (f : Mor X X') : Sb (S M X) :=
  ((S.left M).map f).ker

private def axis (M : C) (f : Mor X X') (Y : R.C) :
    Mor (S (K S M f).obj Y) (S M (X ⊗ₒ Y)) :=
  (S.right Y).map (K S M f).incl ≫ₐ (S.assoc M X Y).hom

private theorem axis_vert (M : C) (f : Mor X X') (Y : R.C) :
    axis S M f Y ≫ₐ (S.left M).map (f ▷ₐ Y) = 0 := by
  have n : (S.right Y).map ((S.left M).map f) ≫ₐ (S.assoc M X' Y).hom =
      (S.assoc M X Y).hom ≫ₐ (S.left M).map (f ▷ₐ Y) :=
    S.assoc_nat (aid M) f (aid Y)
  have e : (K S M f).incl ≫ₐ (S.left M).map f = 0 :=
    (Mor.exact_ker _).seq_eq_zero
  rw [axis, Mor.seq_assoc, ← n, ← Mor.seq_assoc, ← AF.map_seq, e, AF.map_zero, Mor.zero_seq]

private theorem axis_hor (M : C) (f : Mor X X') (g : Mor Y Y') :
    axis S M f Y ≫ₐ (S.left M).map (X ◁ₐ g) =
      (S.left (K S M f).obj).map g ≫ₐ axis S M f Y' := by
  have n : (S.left (S M X)).map g ≫ₐ (S.assoc M X Y').hom =
      (S.assoc M X Y).hom ≫ₐ (S.left M).map (X ◁ₐ g) := by
    have := S.assoc_nat (aid M) (aid X) g
    rw [S.map_aid] at this
    exact this
  have c : (S.right Y).map (K S M f).incl ≫ₐ (S.left (S M X)).map g =
      (S.left (K S M f).obj).map g ≫ₐ (S.right Y').map (K S M f).incl :=
    (S.rightAT g).natural _
  rw [axis, axis, Mor.seq_assoc, ← n, ← Mor.seq_assoc, c, Mor.seq_assoc]

variable {S} {I : Type*} {U : Ultrafilter I} {w : I → ℝ} {l : Length C ℝ}
    {p : R.C → ℝ} {N : I → C} (h : PeakAction U w S l p N)
include h

private theorem axis_rank (f : Mor X X') (Y : R.C) :
    Tendsto (fun i => w i * l.rk (axis S (N i) f Y)) U (𝓝 (nullity p f * p Y)) := by
  have e (M : C) : l.rk (axis S M f Y) =
      l (S (S M X) Y) - l (S ((S.left M).map f).range.obj Y) := by
    rw [axis, l.rk_seq_monic _ (S.assoc ..).hom_monic]
    have t := Mor.short_factor ((S.left M).map f)
    exact eq_sub_of_add_eq (l.rk_add_map_right (h.right Y) t.exact t.epic)
  simp_rw [e, mul_sub]
  rw [nullity, sub_mul]
  exact ((h.balanced X).tests Y).sub ((h.ker f).2.tests Y)

private theorem k_rank (f : Mor X X') (g : Mor Y Y') :
    Tendsto (fun i => w i * l.rk ((S.left (K S (N i) f).obj).map g)) U
      (𝓝 (nullity p f * rkArrow p g)) := by
  simp_rw [l.rk_map_right (h.left _), mul_sub]
  rw [rkArrow, mul_sub]
  exact ((h.ker f).1.tests Y').sub ((h.ker f).1.tests _)

/-- A peak satisfies the joint kernel law. -/
theorem law (hp : ProbeLaw p) : Law p := by
  refine ⟨hp, h.mul, ?_⟩
  intro X Y X' Y' f g
  let t := bip.lift (f ▷ₐ Y) (X ◁ₐ g)
  have e (i) := estimate l (S.left (N i)) _ _ _ _ _
    (axis_vert S (N i) f Y) (axis_hor S (N i) f g)
  have lo := le_of_tendsto_of_tendsto'
    ((h.rank (f ▷ₐ Y)).add (((h.k_rank f g).add (h.axis_rank f Y')).sub
      ((h.ker f).1.tests Y'))) (h.rank t) (fun i => by
        rw [← mul_add, ← mul_sub, ← mul_add]
        exact mul_le_mul_of_nonneg_left (e i).1 (h.weight i))
  have hi := le_of_tendsto_of_tendsto' (h.rank t)
    (((h.k_rank f g).add (h.limit (X ⊗ₒ Y))).sub (h.axis_rank f Y)) (fun i => by
      rw [← mul_add, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (e i).2 (h.weight i))
  have n : rkArrow p (f ▷ₐ Y) = rkArrow p f * p Y := by
    have b := R.rightExact_right Y f.exact_range f.range.proj_epic
    refine (hp.right _ _ b.1 b.2).trans ?_
    change p (_ ⊗ₒ Y) - p (_ ⊗ₒ Y) = _
    rw [h.mul, h.mul, rkArrow, sub_mul]
  change nullity p t = _
  rw [n] at lo
  rw [h.mul] at hi
  simp only [nullity, h.mul] at lo hi ⊢
  linarith only [lo, hi]

end PeakAction

end OAI.NumberTheory.Langlands.FundamentalCurve
