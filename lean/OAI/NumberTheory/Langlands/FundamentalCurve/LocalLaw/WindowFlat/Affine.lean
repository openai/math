module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.CenterChart
import Mathlib.Order.Sublattice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Charts on flats

Extension of simultaneous measurements to a general affine flat in a
window. Use the window of parallel flats to exhibit translations.

An economical characterization of flats parallel to `F`: order-convex
maps majorized pointwise by a shift of `F`. Indeed, the rank excess
over `F` is a convex function bounded above and hence constant,
which forces affineness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

universe u v

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {L : Type v} [Lattice L] [Ranked L] [Window L]

@[expose] public def WindowFlat (F : E → L) : Prop :=
  ∀ x y (t : Fraction), F ((1-t.val) • x + t.val • y) = blend t (F x) (F y)

namespace WindowFlat

private structure Parallel (F f : E → L) : Prop where
  curve : ∀ x y (t : Fraction), f ((1-t.val) • x + t.val • y) ≤ blend t (f x) (f y)
  upper : ∃ s, ∀ x, f x ≤ roll s (F x)

private def half : Fraction := ⟨1/2, by constructor <;> norm_num⟩

private theorem const_excess (d : E → ℝ)
    (cv : ∀ x y, d ((1-(1/2:ℝ)) • x + (1/2:ℝ) • y) ≤ (1-1/2)*d x + 1/2*d y)
    (bd : ∃ s, ∀ x, d x ≤ s) (x y) : d x = d y := by
  let S := Set.range d
  have bs : BddAbove S := bd.imp fun _ h => Set.forall_mem_range.mpr h
  have hi u : d u ≤ sSup S := le_csSup bs (Set.mem_range_self u)
  have eq u : d u = sSup S := by
    have h : sSup S ≤ (1-1/2)*d u + 1/2*sSup S := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨v,rfl⟩
      have j := cv u (v + v - u)
      rw [show (1-(1/2:ℝ)) • u + (1/2:ℝ) • (v + v - u) = v by module] at j
      linarith [hi (v + v - u)]
    linarith [hi u]
  exact (eq x).trans (eq y).symm

variable {F f g : E → L}

private theorem para_sup (hf : Parallel F f) (hg : Parallel F g) : Parallel F (f ⊔ g) where
  curve x y t := sup_le ((hf.curve x y t).trans (blend_mono t le_sup_left le_sup_left))
    ((hg.curve x y t).trans (blend_mono t le_sup_right le_sup_right))
  upper := by
    obtain ⟨a,ha⟩ := hf.upper
    obtain ⟨b,hb⟩ := hg.upper
    exact ⟨a ⊔ b,fun x => sup_le ((ha x).trans (roll_mono le_sup_left _))
      ((hb x).trans (roll_mono le_sup_right _))⟩

private theorem para_roll (hf : Parallel F f) (s) :
    Parallel F (fun x => roll s (f x)) where
  curve x y t := by
    rw [blend_roll, show (1-t.val)*s + t.val*s = s by ring]
    exact (roll s).monotone (hf.curve x y t)
  upper := by
    obtain ⟨a,ha⟩ := hf.upper
    exact ⟨s+a,fun x => ((roll s).monotone (ha x)).trans_eq (roll_roll ..)⟩

variable (H : WindowFlat F)
include H

private theorem rk_para (hf : Parallel F f) (x y) :
    rk (f x) - rk (F x) = rk (f y) - rk (F y) := by
  apply const_excess (fun x => rk (f x) - rk (F x))
  · intro u v
    have p := rk_mono (hf.curve u v half)
    have q := congrArg rk (H u v half)
    rw [rk_blend] at p q
    dsimp only [half] at p q
    linarith
  · obtain ⟨s,hs⟩ := hf.upper
    refine ⟨s,fun x => ?_⟩
    have j := rk_mono (hs x)
    rw [rk_roll] at j
    linarith

private theorem affine (hf : Parallel F f) : WindowFlat f := by
  have eq x : rk (f x) = rk (F x) + (rk (f 0) - rk (F 0)) := by linarith [rk_para H hf x 0]
  intro x y t
  apply eq_of_le_of_rk_ge (hf.curve x y t)
  rw [rk_blend, eq x, eq y, eq (_ + _), H x y, rk_blend]
  linarith

private theorem para_inf (hf : Parallel F f) (hg : Parallel F g) : Parallel F (f ⊓ g) where
  upper := hf.upper.imp fun _ h x => inf_le_left.trans (h x)
  curve x y t := by
    let z := (1-t.val) • x + t.val • y
    have lo : blend t (f x ⊓ g x) (f y ⊓ g y) ≤ f z ⊓ g z := by
      rw [affine H hf x y t, affine H hg x y t]
      exact le_inf (blend_mono t inf_le_left inf_le_left) (blend_mono t inf_le_right inf_le_right)
    suffices blend t (f x ⊓ g x) (f y ⊓ g y) = f z ⊓ g z from this.ge
    have eq u : rk (f u ⊓ g u) = rk (f u) + rk (g u) - rk ((f ⊔ g) u) :=
      eq_sub_of_add_eq' (rk_sup_add_rk_inf ..)
    apply eq_of_le_of_rk_ge lo
    unfold z
    rw [rk_blend, eq, eq, eq, affine H hf x y t, affine H hg x y t,
      affine H (para_sup hf hg) x y t, rk_blend, rk_blend, rk_blend]
    linarith

private theorem para_blend (hf : Parallel F f) (hg : Parallel F g) (r : Fraction) :
    Parallel F (fun x => blend r (f x) (g x)) where
  upper := by
    obtain ⟨a,ha⟩ := (para_sup hf hg).upper
    exact ⟨a,fun x => (blend_mono r le_sup_left le_sup_right).trans
      ((blend_self ..).trans_le (ha x))⟩
  curve x y t := by
    rw [blend_le]
    intro s
    apply (para_inf H (para_roll hf (r.val*s)) (para_roll hg ((r.val-1)*s)) |>.curve x y t).trans
    exact blend_mono t (blend_lower ..) (blend_lower ..)

private theorem para_le (hf : Parallel F f) (hg : Parallel F g) (h : f 0 ≤ g 0) :
    f ≤ g := by
  intro x
  rw [← gap_nonpos,gap_eq]
  have i := rk_para H (para_sup hf hg) x 0
  simp only [Pi.sup_apply,sup_eq_right.mpr h] at i
  linarith [rk_para H hg x 0]

private theorem upper_translate (a : E) : ∃ s, ∀ x, F (x+a) ≤ roll s (F x) := by
  obtain ⟨s,hs⟩ := reach (F (a+a)) (F 0)
  refine ⟨(1-half.val)*0 + half.val*s,fun x => ?_⟩
  have eq (b : E) : F (x+b) = blend half (F (x+x)) (F (b+b)) := by
    rw [← H]
    congr 1
    dsimp [half]
    module
  have e := eq 0
  rw [add_zero,add_zero] at e
  rw [eq,e,← blend_roll,roll_zero]
  exact blend_mono half le_rfl hs

private theorem para_translate (hf : Parallel F f) (a : E) :
    Parallel F (fun x => f (x+a)) where
  curve x y t := by
    rw [show (1-t.val) • x + t.val • y + a = (1-t.val) • (x+a) + t.val • (y+a) by module]
    exact hf.curve ..
  upper := by
    obtain ⟨r,hr⟩ := hf.upper
    obtain ⟨s,hs⟩ := upper_translate H a
    exact ⟨r+s,fun x => (hr _).trans (((roll r).monotone (hs x)).trans_eq (roll_roll ..))⟩

private def plane : Sublattice (E → L) :=
  ⟨{f | Parallel F f},
    fun _ hf _ hg => para_sup hf hg,
    fun _ hf _ hg => para_inf H hf hg⟩

local instance planeRank : Ranked (plane H) where
  rk f := rk (f.val 0)
  rk_strictMono := by
    intro f g h
    refine rk_strictMono (lt_of_le_not_ge (h.le 0) (fun w => h.not_ge ?_))
    exact para_le H g.2 f.2 w
  rk_sup_add_rk_inf _ _ := rk_sup_add_rk_inf ..

local instance planeWindow : Window (plane H) where
  roll s := {
    toFun := fun f => ⟨_,para_roll f.2 s⟩
    invFun := fun f => ⟨_,para_roll f.2 (-s)⟩
    left_inv := fun f => Subtype.ext (funext fun x => by
      change roll (-s) (roll s (f.val x)) = _
      rw [roll_roll, neg_add_cancel, roll_zero])
    right_inv := fun f => Subtype.ext (funext fun x => by
      change roll s (roll (-s) (f.val x)) = _
      rw [roll_roll, add_neg_cancel, roll_zero])
    map_rel_iff' := ⟨fun h x => (roll s).le_iff_le.mp (h x),
      fun h x => (roll s).monotone (h x)⟩ }
  roll_zero f := Subtype.ext (funext fun x => roll_zero (f.val x))
  roll_roll a b f := Subtype.ext (funext fun x => roll_roll _ _ (f.val x))
  roll_mono _ _ h f x := roll_mono h (f.val x)
  rk_roll a f := rk_roll a (f.val 0)
  reach f g := (reach (f.val 0) (g.val 0)).imp fun t => para_le H f.2 (para_roll g.2 t)
  blend t f g := ⟨_,para_blend H f.2 g.2 t⟩
  blend_self t f := Subtype.ext (funext fun x => blend_self t (f.val x))
  blend_mono t _ _ _ _ hf hg x := blend_mono t (hf x) (hg x)
  blend_roll t a b f g := Subtype.ext (funext fun x => blend_roll t a b (f.val x) (g.val x))
  rk_blend t f g := rk_blend t (f.val 0) (g.val 0)

private def translate (a : E) : plane H ≃o plane H where
  toFun f := ⟨_,para_translate H f.2 a⟩
  invFun f := ⟨_,para_translate H f.2 (-a)⟩
  left_inv f := Subtype.ext (funext fun x => congrArg f.val (neg_add_cancel_right x a))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val (add_neg_cancel_right x a))
  map_rel_iff' := by
    intro f g
    change (∀ x, f.val (x+a) ≤ g.val (x+a)) ↔ ∀ x, f.val x ≤ g.val x
    exact ⟨fun h x => by simpa only [sub_add_cancel] using h (x-a), fun h x => h _⟩

private theorem center (a : E) : Center (translate H a) := by
  have mid (f : plane H) (x s) :
      blend half (roll s (f.val (x+a))) (roll (-s) (f.val (x + -a))) = f.val x := by
    rw [blend_roll, show (1-half.val)*s + half.val * -s = 0 by dsimp [half]; ring, roll_zero,
      ← affine H f.2]
    apply congrArg f.val
    dsimp [half]
    module
  refine ⟨fun _ _ => rfl,fun f s x => ?_,fun f s x => ?_⟩
  · exact (blend_self half _).symm.trans_le
      ((blend_mono half inf_le_left inf_le_right).trans_eq (mid f x s))
  · exact (mid f x s).symm.trans_le
      ((blend_mono half le_sup_left le_sup_right).trans_eq (blend_self ..))

/-- A chart on a flat. Readings automatically form a random linear form,
since chart readings respect interpolation. -/
public theorem chart :
    ∃ (W : WideEnsemble.{max u v}) (C : Chart (F 0) W.mean),
      ∀ x, ∃ v, C.reads (F x) v := by
  let o : plane H := ⟨F, (show Parallel F F from
    ⟨fun _ _ _ => (H ..).le, 0, fun x => (roll_zero (F x)).ge⟩)⟩
  have comm (a b) : Commute (translate H a) (translate H b) := by
    unfold Commute SemiconjBy
    ext f x
    exact congrArg f.val (add_right_comm x a b)
  obtain ⟨W,D,h⟩ := center_chart o (translate H) (center H) comm
  let C : Chart (F 0) W.mean := {
    reads := fun x v => ∃ f : plane H, f.val 0 = x ∧ D.reads f v
    full := W.full
    base := ⟨o,rfl,D.base⟩
    continuous := by rintro _ _ ⟨_,rfl,h⟩; exact D.continuous h
    rk_eq := by rintro _ _ ⟨_,rfl,h⟩; exact D.rk_eq h
    shift := by rintro _ _ ⟨f,rfl,h⟩ t; exact ⟨roll t f,rfl,D.shift h t⟩
    sup := by rintro _ _ _ _ ⟨f,rfl,h⟩ ⟨g,rfl,k⟩; exact ⟨f ⊔ g,rfl,D.sup h k⟩
    inf := by rintro _ _ _ _ ⟨f,rfl,h⟩ ⟨g,rfl,k⟩; exact ⟨f ⊓ g,rfl,D.inf h k⟩ }
  refine ⟨W,C,fun x => ?_⟩
  obtain ⟨v,hv⟩ := h x
  exact ⟨_, translate H x o, congrArg F (zero_add x), hv.forward D.base⟩

end WindowFlat
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
