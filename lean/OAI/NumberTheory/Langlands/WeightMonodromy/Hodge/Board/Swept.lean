module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board.Crosswind
import OAI.NumberTheory.Langlands.Rudder

/-!
# Riding the shear

Complete both W/E archive productions from Crosswind.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board

open PageMatrix
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
  {B : Blocks p} {t : Run} {J : ℕ} {ρ : Reel}
  (D : Board A B t J ρ) (r : Rules p A) (i : Fin B.r)

variable {D r i} {h : B.X → D.S} {x : D.S}

namespace Wake

open Langlands

variable (w : D.Wake r i h x)
include w

lemma pair_nonneg {p : D.S} (hp : ∀ j, 0 ≤ pairing (h j) p) :
    0 ≤ pairing x p :=
  (Finset.sum_nonneg (fun j _ => mul_nonneg zero_le_one (hp j))).trans (w.sum.pairing_le p)

lemma transverse (l) {f} (e : D.Exterior f) :
    ConeTransverse ((D.read l).pos f) ((D.read l).neg f) x := by
  have hp := w.pair_nonneg (fun j => (w.spectator l j e).1)
  have hn := w.pair_nonneg (fun j => (w.spectator l j e).2)
  have o := (D.read l).opposite e.idem
  exact ⟨o, by linarith only [hp, hn, o.sum_le x], by linarith only [hp, hn, o.sum_le x]⟩

lemma blown_pair (l) {f} (e : D.Exterior f) :
    pairing x ((D.read l).pos ((1 + D.breeze r i l) * f)) = 0 := by
  simpa only [mul_zero, SplitBook.pos_zero, coneAdd_zero, (w.transverse l e).left] using
    w.free l (Exterior.zero D) e

lemma back_transverse (l) {f} (e : D.Exterior f) :
    ConeTransverse ((D.read l).pos f) ((D.read l).neg f)
      (coneAdd x ((D.read l).neg D.fullX)) :=
  (w.transverse l e).add
    ((D.read l).neg_transverse e.idem D.full_idem.vreg e.left)

lemma in_back (l) {f} (e : D.Exterior f) :
    coneAdd x ((D.read l).pos f) =
      coneAdd (coneAdd x ((D.read l).neg D.fullX))
        ((D.read l).pos (D.fullX + f)) := by
  have hb := w.back_transverse l e
  have ht := (D.read l).pos_transverse e.idem D.full_idem.vreg e.right
  rw [(D.read l).pos_orth e.orth, ← (hb.parallel.flat ht.parallel).assoc, w.slide]

lemma ride (l) {f} (e : D.Exterior f)
    (hedge : 0 ≤ pairing (coneAdd x ((D.read l).neg D.fullX))
      ((D.read l).pos ((1 + D.breeze r i l) * f))) :
    coneAdd x ((D.read l).pos f) =
      coneAdd x ((D.read l).pos ((1 + D.breeze r i l) * f)) := by
  let y := (D.read l).pos f
  let z := (D.read l).pos ((1 + D.breeze r i l) * f)
  have d := e.blown_idem r i l
  have hzz := (D.read l).pos_self d.vreg
  have hp : pairing z z ≤ pairing (coneAdd x y) z := by
    rw [w.in_back l e, hzz]
    have h := (D.read l).pos_le_pair e.orth.add.vreg d.vreg d.vreg
      ⟨_, e.covers r i l⟩ ⟨_, d⟩
    exact (add_le_add hedge h |>.trans (pairing_coneAdd_ge ..)).trans' (zero_add _).symm.le
  have hyz : pairing y y = pairing z z := by
    rw [(D.read l).pos_self e.idem.vreg, hzz, e.blown_rk]
  change coneAdd x y = coneAdd x z
  rw [eq_comm, ← dist_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_coneAdd_self,
    pairing_coneAdd_self, hyz, (w.transverse l e).left, w.blown_pair l e]
  have h := pairing_coneAdd_ge x z (coneAdd x y)
  rw [pairing_comm x, pairing_coneAdd_left, pairing_comm z, (w.transverse l e).left] at h
  linarith only [hp, h]

variable (s : D.Sound)
include s

lemma top_ride (l) :
    coneAdd x ((D.read l).pos D.topOp) =
      coneAdd x ((D.read l).pos ((1 + D.breeze r i l) * D.topOp)) := by
  apply w.ride _ s.exterior_top
  have hp := D.exterior_pad
  have hy := s.exterior_yTail
  rw [topOp, mul_add, (D.read l).pos_orth (hp.blown_orth _ _ hy s.orth_pad l),
    D.breeze_pad, pairing_comm]
  apply le_trans _ (pairing_coneAdd_ge ..)
  rw [pairing_comm, (w.back_transverse l hp).left, zero_add, pairing_comm]
  exact w.edge l

lemma start (l) (Q : ℕ → Matrix B.U B.Y A) :
    (B.s : ℝ) + 1 - B.s * t.yBits.val ≤
      pairing (coneAdd x ((D.read l).pos D.topOp))
        (D.cap l (B.ix J) (fun n _ => Q n)
          (fun n m => Q n * r.row i (ρ.shift l n * ρ.label n m))) := by
  have e := s.exterior_wing Q
  rw [w.top_ride s, D.windWing, w.free l s.exterior_top e]
  apply le_trans _ (pairing_coneAdd_ge ..)
  rw [(w.transverse l e).left, zero_add]
  exact s.wing_overlap l Q

lemma initial (l) (a : Static t) :
    a.value B ≤ pairing (coneAdd x ((D.read l).pos D.topOp)) (D.staticRay l a) := by
  have hx : pairing x (D.staticRay l a) = 0 := by
    cases a with
    | suffix => exact (w.transverse l s.exterior_top).left
    | negPad => exact (w.transverse l D.exterior_pad).right
    | negY => exact (w.transverse l s.exterior_yHead).right
    | lift d => exact (w.transverse l (s.exterior_span d)).left
  apply le_trans _ (pairing_coneAdd_ge ..)
  rw [hx, zero_add]
  exact s.static_charge l a

lemma budget (l) :
    dist (coneAdd x ((D.read l).pos D.topOp)) 0 ^ 2 ≤
      B.r * B.s * (1 - t.xBits.val) + Static.value (t := t) B .suffix := by
  rw [← pairing_self, pairing_coneAdd_self, w.energy, s.suffix_self,
    (w.transverse l s.exterior_top).left, mul_zero, add_zero]

lemma consumed (l) :
    B.r * B.s * (1 - t.xBits.val) ≤
      ∑ j, pairing (coneAdd x ((D.read l).pos D.topOp)) (h j) := by
  rw [← w.energy, ← w.sum.eq]
  apply Finset.sum_le_sum
  intro j _
  rw [one_mul]
  apply le_trans _ (pairing_coneAdd_ge ..)
  rw [pairing_comm (h j), pairing_comm ((D.read l).pos _)]
  exact le_add_of_nonneg_right (w.spectator l j s.exterior_top).1

end Wake

namespace Crosswind
variable {E : Board A B t J ρ} {grade : D.S → E.S}
variable (c : D.Crosswind E r i grade h x)
include c

lemma cancel (hw : ∀ n, (t.s n).kx = (t.s n).ky) (l) :
    coneAdd (grade (coneAdd x ((D.read l).pos D.topOp))) (E.nX l) =
      E.staticRay l .suffix := by
  obtain ⟨h', jj, support⟩ := c.persist hw
  let x' := coneAdd x ((D.read l).pos D.topOp)
  let z := grade x'
  let y := (E.read l).pos E.topOp
  have hy : pairing y y ≤ pairing z y := by
    rw [c.es.suffix_self]
    exact (c.wake.initial c.ds l .suffix).trans (c.static_grade ..)
  have hh : B.r * B.s * (1 - t.xBits.val) ≤ -(pairing z (E.nX l)) := by
    rw [pairing_comm]
    exact (c.wake.consumed c.ds l).trans
      ((Finset.sum_le_sum fun j _ =>
        (jj j x').trans_eq (pairing_comm ..)).trans (support l z))
  have hz : pairing z z ≤ B.r * B.s * (1 - t.xBits.val) + pairing y y := by
    rw [c.es.suffix_self, pairing_self]
    exact (pow_le_pow_left₀ dist_nonneg (c.norm_grade x') 2).trans (c.wake.budget c.ds l)
  change coneAdd z (E.nX l) = y
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_coneAdd_self, c.es.nX_self]
  have h0 : 0 ≤ pairing (E.nX l) y := c.es.nX_pair l
  linarith only [hy, hh, hz, h0, pairing_coneAdd_ge z (E.nX l) y]

public theorem exists_archive : Nonempty (Archive r B t i J) := by
  obtain ⟨l₀⟩ := ρ.existsLayout
  exact ⟨{
    reel := ρ
    D := D
    E := E
    ds := c.ds
    es := c.es
    centerOK := c.centerOK
    grade := grade
    jensen := c.jensen
    norm_grade := fun z => pow_le_pow_left₀ dist_nonneg (c.norm_grade z) _
    static_grade := c.static_grade
    x := coneAdd x ((D.read l₀).pos D.topOp)
    budget := c.wake.budget c.ds l₀
    initial l a := by
      rw [c.ds.suffix_static l₀ l]
      exact c.wake.initial c.ds l a
    start l Q := by
      rw [c.ds.suffix_static l₀ l]
      exact c.wake.start c.ds l Q
    cancel hw l := by
      rw [c.ds.suffix_static l₀ l]
      exact c.cancel hw l }⟩

end Crosswind
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board
