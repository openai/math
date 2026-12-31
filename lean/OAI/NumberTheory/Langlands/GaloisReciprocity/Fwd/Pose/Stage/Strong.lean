module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Low
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Horizontal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact

/-!
# Strong horizontality

A horizontal trajectory whose high specialization matches offset specialization
on the thin page of any box. Such trajectories specialize *exactly* on that
page: for offset by low exactness, for high by comparing meet ranks. Hence,
specialize exactly even on the deep page by gap monotonicity. This is a sublattice
closed under pushes and uniform limits.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

structure Strong (A : d.R.Bundle) (x : ℝ → A.Cut) : Prop extends d.Horizontal A x where
  thin (B : Box d.L) : (d.thin B).print A (x ∘ high) = (d.thin B).print A (x ∘ offset)

variable {d} {A C : d.R.Bundle} {x y : ℝ → A.Cut}

namespace Page

variable {J : d.Page}

def post (f : Mor A.obj C.obj) (X : J.Panel A) : J.Panel C :=
  fun t => ((J.red t).map f).push (X t)

theorem gap_post (f : Mor A.obj C.obj) (X Y : J.Panel A) :
    gap (J.hit (post f X)) (J.hit (post f Y)) ≤ gap (J.hit X) (J.hit Y) :=
  (mass_hit_gap ..).le (mass_hit_gap ..) (.of_forall fun _ => d.R.gap_push ..)


theorem post_le_print (f : Mor A.obj C.obj) (y : Row → A.Cut) :
    J.hit (post f (J.showPanel A y)) ≤ J.print C (fun t => (A.map C f).push (y t)) :=
  hit_le_hit _ _ (.of_forall fun _ => Specialization.push_sp_le _ _ _ _ _ _ le_rfl)

theorem gap_print_push {x : Row → A.Cut} (hx : d.Low J.slot x)
    (y : Row → A.Cut) {f : Mor A.gen C.gen} (hf : A.Integral C f) :
    gap (J.print C (fun t => f.push (x t))) (J.print C (fun t => f.push (y t))) ≤
    gap (J.print A x) (J.print A y) := by
  obtain ⟨f,rfl⟩ := hf
  rw [J.print_push f hx]
  exact (gap_anti_right (post_le_print f y) _).trans (gap_post ..)

theorem print_push_mono {x y : Row → A.Cut} (hx : d.Low J.slot x)
    (h : J.print A x ≤ J.print A y) {f : Mor A.gen C.gen} (hf : A.Integral C f) :
    J.print C (fun t => f.push (x t)) ≤ J.print C (fun t => f.push (y t)) :=
  gap_eq_zero.mp <| le_antisymm ((gap_print_push hx y hf).trans_eq (gap_eq_zero.mpr h))
    (gap_nonneg ..)

end Page

theorem Horizontal.low (hx : d.Horizontal A x) (B) : d.Low B (x ∘ offset) :=
  (d.low_offset B).map hx.continuous

section
variable [d.Stable]

namespace Horizontal

variable (hx : d.Horizontal A x) (hy : d.Horizontal A y) (J : d.Page) (s : Row → ℝ)

include hx

theorem rk_print : rk (J.print A (x ∘ s)) = J.slot.mass * rk (x 0) :=
  J.rk_print A _ _ (.of_forall fun _ => hx.rank _)

include hy

theorem gap_print_le :
    gap (J.print A (x ∘ s)) (J.print A (y ∘ s)) ≤ J.slot.mass * gap (x 0) (y 0) := by
  conv_rhs => rw [gap,mul_sub, ← hx.rk_print J s, ← (hx.inf hy).rk_print J s]
  exact J.gap_print_le ..

theorem dist_print_le :
    dist (J.print A (x ∘ s)) (J.print A (y ∘ s)) ≤ J.slot.mass * dist (x 0) (y 0) := by
  rw [dist_eq_rdist, rdist,dist_eq_rdist,rdist,mul_add]
  exact add_le_add (hx.gap_print_le hy J s) (hy.gap_print_le hx J s)

end Horizontal

namespace Strong

variable (hx : d.Strong A x) (hy : d.Strong A y)

include hx

theorem push (hc : C.Neutral) {f : Mor A.gen C.gen} (hf : A.Integral C f) :
    d.Strong C (fun t => f.push (x t)) := by
  have k := hx.toHorizontal.push hc hf
  exact ⟨k, fun B =>
    (eq_of_le_of_rk_ge (Page.print_push_mono (hx.toHorizontal.low _) (hx.thin B).ge hf)
      ((k.rk_print _ high).trans (k.rk_print _ offset).symm).le).symm⟩

include hy

theorem exact (J : d.Page) : J.Exact A (x ∘ high) (y ∘ high) := by
  have h B : (d.thin B).Exact A (x ∘ high) (y ∘ high) := by
    refine eq_of_le_of_rk_ge (le_inf (Page.print_mono _ _ inf_le_left)
      (Page.print_mono _ _ inf_le_right)) ?_
    rw [hx.thin B, hy.thin B,
      ← ((d.thin B).exact_of_low (hx.toHorizontal.low _) (hy.toHorizontal.low _)).inf]
    have k := hx.toHorizontal.inf hy.toHorizontal
    exact ((k.rk_print _ offset).trans (k.rk_print _ high).symm).le
  cases J with
  | deep B => exact (h B).deep
  | thin B => exact h B

theorem inf : d.Strong A (fun t => x t ⊓ y t) :=
  ⟨hx.toHorizontal.inf hy.toHorizontal, fun B =>
    (hx.exact hy _).inf.trans <| by
      rw [hx.thin, hy.thin]
      exact ((d.thin B).exact_of_low (hx.toHorizontal.low _) (hy.toHorizontal.low _)).inf.symm⟩

theorem sup : d.Strong A (fun t => x t ⊔ y t) :=
  ⟨hx.toHorizontal.sup hy.toHorizontal, fun B =>
    (hx.exact hy _).sup.trans <| by
      rw [hx.thin, hy.thin]
      exact ((d.thin B).exact_of_low (hx.toHorizontal.low _) (hy.toHorizontal.low _)).sup.symm⟩

omit hx hy

theorem of_approx (approx : ∀ ε : ℝ, 0 < ε →
    ∃ y, d.Strong A y ∧ ∀ t, dist (x t) (y t) ≤ ε) : d.Strong A x := by
  have h : d.Horizontal A x := Horizontal.of_approx fun ε he => by
    obtain ⟨y,k,near⟩ := approx ε he
    exact ⟨y,k.toHorizontal,near⟩
  refine ⟨h, fun B => dist_le_zero.mp (le_of_forall_pos_le_add fun ε he => ?_)⟩
  let J := d.thin B
  obtain ⟨y,k,near⟩ := approx _ (div_pos (half_pos he) J.slot.mass_pos)
  have g s := (h.dist_print_le k.toHorizontal J s).trans ((le_div_iff₀' J.slot.mass_pos).mp (near 0))
  rw [zero_add, ← add_halves ε]
  apply (dist_triangle _ (J.print A (y ∘ high)) _).trans
  refine add_le_add (g high) ?_
  rw [dist_comm, k.thin B]
  exact g offset

end Strong

theorem strong_clear (hA : A.Neutral) {x} (hx : A.Clear x) :
    d.Strong A (fun _ => x) :=
  ⟨d.horizontal_clear hA hx, fun _ => rfl⟩


end

variable (d) (B : Box d.L) {D E : Box d.L}

theorem lens_trim (h : Trim D E) :
    ∀ᶠ t in d.samples B, Lens t.2 1 (D.shift (offset t)) (E.shift (high t)) ((d.thin B).depth t) := by
  have g := (d.factor_small.mul
    (tendsto_const_nhds (x := B.age) |>.sub d.probe.age))
  rw [zero_mul] at g
  filter_upwards [(d.thin B).depth_pos, (g.comp (d.samples_tendsto B)).eventually
    (ge_mem_nhds (mul_pos (sub_pos.mpr h.age) D.band.lower_pos))] with t ht he
  refine ⟨?_, h.age, ht, ?_⟩
  · simp only [shifted,Box.shift_band,FBand.le_iff,FBand.shift_lo,FBand.shift_hi,
      Int.cast_one, one_mul, add_assoc,offset,sub_add_cancel]
    exact ⟨by gcongr; exact h.lo.le, by gcongr; exact h.hi.le⟩
  let a := (D.shift (offset t)).band
  have ah : a.lower ≤ (shifted t.2 1 a).lower := by
    simpa [shifted, FBand.lower] using (logPrime_pos t.2).le
  unfold a at ah
  rw [d.depth_compare,d.deep_depth, aperture, min_eq_left ah,FBand.lower,Box.shift_band,
    FBand.shift_lo,Real.exp_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    (logPrime_pos _).le

variable {n : ℕ}

/-- Slot trajectory. -/
abbrev path (n : ℕ) (D : Box d.L) (s : ℝ) := (d.T n).slot (D.shift s)

theorem strong_slot [d.Stable] (fit : E.mass ≤ (d.T n).width) :
    d.Strong (d.base n) (d.path n E) := by
  refine ⟨d.horizontal_slot fit, fun B => ?_⟩
  let F D s := (d.thin B).print (d.base n) (d.path n D ∘ s)
  have rank (D : Box d.L) s (h : D.mass ≤ (d.T n).width) : rk (F D s) = B.mass * D.mass :=
    (d.thin B).rk_print _ _ _ (.of_forall fun t => by
      rw [Function.comp_apply,path,d.rk_slot,mass_shift]
      rwa [mass_shift])
  have full : B.mass * E.mass ≤ rk (F E high ⊓ F E offset) := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨D,h,_,hε⟩ := exists_trim E B.mass he
    have fd := h.mass_lt.le.trans fit
    have low : F D offset ≤ F E offset :=
      Page.print_mono _ _ (fun t => (d.valid n).mono (h.shift _).le (by rwa [mass_shift]))
    have hi : F D offset ≤ F E high := by
      apply Page.hit_le_hit
      filter_upwards [d.samples_mem B, d.lens_trim B h] with t ht g
      exact (d.valid n).lens ht abs_one (by rwa [mass_shift]) (by rwa [mass_shift]) g
    refine le_trans ?_ (add_le_add (rk_mono (le_inf hi low)) (le_refl ε))
    rw [rank D _ fd, ← sub_le_iff_le_add', ← mul_sub]
    exact hε.le
  exact (eq_of_le_of_rk_ge inf_le_left ((rank E high fit).trans_le full)).symm.trans
    (eq_of_le_of_rk_ge inf_le_right ((rank E offset fit).trans_le full))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
