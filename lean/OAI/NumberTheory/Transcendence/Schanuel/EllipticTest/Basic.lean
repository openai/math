module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Projection
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Uniformity
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Quadrilateral
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.TailBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc
import OAI.NumberTheory.Transcendence.Schanuel.Register.DiskProducts
import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSquares
import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Calibration
import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Radius
import OAI.NumberTheory.Transcendence.Schanuel.Return.Products
import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalRegister
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Projection

/-!
# Vertical calibration of pairs

`EllipticTest s x y` applies `TwinTest` to the family of states with a uniform
tail bound that are fixed in the limiting metric by the returns in `s`.
The relation is preserved by interpolation and passage to limits.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Return Growth LimitState Register EllipticReturn Filter
open scoped Alphabet unitInterval

variable {ι : Type} {s : RotationTree ι GaussianGL → Prop} {n : ι → ℕ} {α β : Type} [Finite α] [Finite β]
variable {B : ScaledFamily ι} [∀ i, (B.arena i).Buffered]

namespace EllipticTest

open Strand

/-- Our chosen base family -/
private def river (B : ScaledFamily ι) [∀ i, (B.arena i).Buffered]
    (s : RotationTree ι GaussianGL → Prop) : BaseFam B :=
  fun {S} x => StateFamily.UniformTail S.hot x ∧
    ∀ p, s p → StateFamily.sq (repaint p x) x = 0

private lemma grounded : Grounded (river B s) where
  hot S := ⟨.refl _, fun p _ => by rw [repaint_hot]; exact StateFamily.sq_self _⟩
  zip e _ hx := ⟨by rw [← e.hot]; exact hx.1.run _, fun p hp => by
    rw [Zip.repaint_send, Zip.send_sq]; exact hx.2 p hp⟩
  mate hx hy := ⟨by rw [hot_prod]; exact hx.1.pack hy.1, fun p hp => by
    rw [repaint_mate, sq_mate, hx.2 p hp, hy.2 p hp, add_zero]⟩

end EllipticTest

variable [StateSpace.Facts]

open EllipticTest in
/-- Vertical calibration -/
def EllipticTest (s : RotationTree ι GaussianGL → Prop) (x y : Register B n α) : Prop :=
  TwinTest (river B s) (pair x y)

namespace EllipticTest

open Strand

section
variable {x x' y y' : Register B n α}

private lemma woven (h : EllipticTest s x y) : TwinTest (river B s) (pair x y) := h

lemma congr (h : EllipticTest s x y) (hx : sq x x' = 0) (hy : sq y y' = 0) :
    EllipticTest s x' y' :=
  h.woven.congr (by rw [sq_pair, hx, hy, add_zero])

lemma geo (h : EllipticTest s x y) (h' : EllipticTest s x' y') (t : I) :
    EllipticTest s (LimitState.geo x x' t) (LimitState.geo y y' t) := by
  rw [EllipticTest, ← geo_pair]
  exact h.woven.geo h'.woven grounded _

lemma lim {u v : ℕ → Register B n α} (h : ∀ k, EllipticTest s (u k) (v k))
    (hu : SqLim u x) (hv : SqLim v y) : EllipticTest s x y :=
  TwinTest.lim (fun k => (h k).woven) (hu.pair hv)

variable {a b : Register B n β}

lemma product (h : EllipticTest s x y) (h' : EllipticTest s a b) :
    EllipticTest s (pair x a) (pair y b) := by
  rw [EllipticTest, ← braid_pair]
  exact h.woven.braid h'.woven grounded

omit [∀ i, (B.arena i).Buffered] in
private lemma here_two : Here (anchor _ _ 1) (pair x a) ↔
    Here (anchor _ _ 1) x ∧ Here (anchor _ _ 1) a := by
  rw [← pair_anchor, here_pair]

lemma unpair (h : EllipticTest s (pair x a) (pair y b))
    (hx : Here (anchor _ _ 1) (pair x a))
    (hy : Here (anchor _ _ 1) (pair y b)) :
    EllipticTest s x y ∧ EllipticTest s a b := by
  rw [EllipticTest, ← braid_pair] at h
  rw [here_two] at hx hy
  refine ⟨?_, ?_⟩
  · exact h.fst grounded (here_two.mpr ⟨hx.2, hy.2⟩).normal.symm.sq_finite.choose_spec
  · exact h.snd grounded (here_two.mpr ⟨hx.1, hy.1⟩).normal.symm.sq_finite.choose_spec

private lemma base_pair
    (hf : MetricFixed s (pair x y))
    (hx : UniformTail (anchor _ _ 1) x)
    (hy : UniformTail (anchor _ _ 1) y)
    {v : (loom B n α).At}
    (hv : v.Represents (pair x y)) :
    river B s v := by
  refine ⟨((StateFamily.represents_anchor ..).finance_iff hv).mpr ?_, fun p hp => ?_⟩
  · rw [← pair_anchor]
    exact (hx.pack hy).relabel (.addEquiv _)
  · exact ((paint_represents p hv).sq_eq hv).trans (hf p hp)

/-- Inclusion of MetricFixed pairs satisfying the tail condition. -/
lemma of_fast
    (hf : MetricFixed s (pair x y))
    (hx : UniformTail (anchor _ _ 1) x)
    (hy : UniformTail (anchor _ _ 1) y) :
    EllipticTest s x y :=
  Steady.base (base_pair hf hx hy (pair x y).represents) grounded

/-- Disc propagation from MetricFixed and UniformTail on the rim. -/
lemma disc {u v : (ι → ClosedUnitDisc) → Register B n α}
    (hu : Disc u) (hv : Disc v)
    (hf : ∀ w, MetricFixed s (pair (u (rim w)) (v (rim w))))
    (h₁ : ∀ w, UniformTail (anchor _ _ 1) (u (rim w)))
    (h₂ : ∀ w, UniformTail (anchor _ _ 1) (v (rim w)))
    (z : ι → ClosedUnitDisc) :
    EllipticTest s (u z) (v z) := by
  obtain ⟨f, h, -, hf'⟩ := hu.pair hv
  rw [EllipticTest, TwinTest.via (hf' z)]
  refine (Pass.rim (S := loom B n α) f h (fun w => Pass.base ?_) (fun i => z i)
    (fun i => (z i).property)).steady grounded
  exact base_pair (hf w) (h₁ w) (h₂ w) (hf' (rim w))

omit [StateSpace.Facts] [∀ i, (B.arena i).Buffered] in
private lemma repaint_const (g : GaussianGL) {S : Strand B} (v : S.At) :
    repaint (.const g) v = turnBy g v := by
  funext i
  rw [repaint_apply, RotationTree.const, RotationTree.run, BoundaryRotation.const_run]

/-- Any constant rotation in the script class fixes EllipticTest pairs in the hot normal component. -/
lemma rotational (h : EllipticTest s x y)
    (hx : Here (anchor _ _ 1) x) (hy : Here (anchor _ _ 1) y)
    (g : GaussianGL) (hg : s (.const g)) :
    paint (.const g) (pair x y) = pair x y := by
  have hh := here_two.mpr ⟨hx, hy⟩
  have hrot := hh.relabel (.addEquiv (fun _ => rotorAdd _ _ g))
  rw [relabel_anchor (.addEquiv _)] at hrot
  simp only [rotorAdd_toEquiv, ← paint_const] at hrot
  apply (hrot.normal₂ hh).eq
  rw [← (paint_represents _ (pair x y).represents).sq_eq (pair x y).represents]
  change StateFamily.sq (repaint (S := loom B n α) _ _) _ = 0
  rw [repaint_const]
  refine h.woven.steady.movement g (fun T z hz => ?_)
  rw [← repaint_const]
  exact hz.2 _ hg

lemma imaginaryInvariant (h : EllipticTest s x y)
    (hc : Charged s)
    (hx : Here (anchor _ _ 1) x) (hy : Here (anchor _ _ 1) y) :
    ImaginaryInvariant x ∧ ImaginaryInvariant y := by
  rw [← dye_imag, ← dye_imag, ← pair_inj, ← paint_phase]
  exact h.rotational hx hy _ hc.imag_ok

end

/-! ## DigitScale conclusions -/

variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {x x' y y' : Register M.toScaledFamily n α}
local notation "H" => anchor M.toScaledFamily _ 1

omit [StateSpace.Facts] in
private lemma spinner' (hl : Lit M) (hf : Fits M.U s) :
    HasSpinner (river M.toScaledFamily s) (cayley EllipticReturn.M) := by
  apply spinner M hl hf
  intro T z hz
  refine ⟨hz.2, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hz.1.symm.dist_bounded
    obtain ⟨b, hb⟩ := exists_gt (max 0 c)
    obtain ⟨hp, h⟩ := max_lt_iff.mp hb
    exact ⟨b, hp, hc.mono fun _ hi => hi.trans_lt h⟩
  · intro ε he
    obtain ⟨r, hr, h⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (hz.1.symm.eventually (half_pos he))).exists
    refine ⟨r, hr, h.mono fun i hi => ?_⟩
    rw [show r / √(M.weight i) = r * √(M.r i) by
      rw [M.weight_eq, Real.sqrt_inv, div_inv_eq_mul]] at hi
    exact hi.trans_lt (half_lt_self he)

lemma norm (h : EllipticTest s x y)
    (hc : Charged s) (hl : Lit M) (hf : Fits M.U s)
    (hx : Here H x) (hy : Here H y) :
    sq H x = sq H y :=
  let ⟨px, py⟩ := h.imaginaryInvariant hc hx hy
  h.woven.gauge (spinner' hl hf) px py hx.normal.sq_finite hy.normal.sq_finite

omit [∀ i, (M.arena i).Buffered] in
private lemma deficit (hx : Here H x) (hx' : Here H x') :
    x = x' ↔ sq H (LimitState.geo x x' CAT.halfTime) = (sq H x + sq H x') / 2 := by
  constructor
  · rintro rfl
    simp
  · intro he
    refine (hx.normal₂ hx').eq (le_antisymm ?_ (sq_ge_zero ..))
    have h := sq_geo H x x' CAT.halfTime
    rw [he, CAT.coe_halfTime] at h
    rw [map_div₀, map_one, map_ofNat] at h
    linear_combination 4 * h

lemma inj (h : EllipticTest s x y) (h' : EllipticTest s x' y')
    (hc : Charged s) (hl : Lit M) (hf : Fits M.U s)
    (hx : Here H x) (hy : Here H y)
    (hx' : Here H x') (hy' : Here H y') :
    x = x' ↔ y = y' := by
  rw [deficit hx hx', deficit hy hy', h.norm hc hl hf hx hy, h'.norm hc hl hf hx' hy',
    (h.geo h' _).norm hc hl hf (hx.geo hx' _) (hy.geo hy' _)]

variable [Return.Facts]

lemma projected {u v r : Register M.toScaledFamily n (α ⊕ α)}
    (h : EllipticTest s u v)
    (hr : Seat s r) (hu : Here r u) (hv : Here r v) :
    EllipticTest s (press s r u) (press s r v) :=
  (projectionLaws M).press_rel (EllipticTest s) hr hu hv lim geo
    (fun p _ => fun h => h.woven.paint p) h

lemma ladder (h : EllipticTest s x y) (h' : EllipticTest s x' y')
    (hc : Charged s)
    (hx : Here H x) (hy : Here H y)
    (hx' : Here H x') (hy' : Here H y') :
    EllipticTest s (fit s H x x').1 (fit s H y y').1 ∧
    EllipticTest s (fit s H x x').2 (fit s H y y').2 := by
  have hot : Seat s (H : Register M.toScaledFamily n (α ⊕ α)) := seat_hot _
  have ha := here_two.mpr ⟨hx, hx'⟩
  have hb := here_two.mpr ⟨hy, hy'⟩
  have split {a b} := (projectionLaws M).pair_fit (x := a) (y := b) hc hot ⟨_, _, pair_anchor _⟩
  apply unpair
  · rw [split ha, split hb]
    exact (h.product h').projected hot ha hb
  · rw [split ha]
    exact (projectionLaws M).here_press hot ha
  · rw [split hb]
    exact (projectionLaws M).here_press hot hb

end EllipticTest
end OAI.NumberTheory.Transcendence.Schanuel
