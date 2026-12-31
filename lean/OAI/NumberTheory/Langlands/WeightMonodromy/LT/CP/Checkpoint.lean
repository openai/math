module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shop
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Prices
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Tower

/-!
# Replay a height packet

Packet supplies the layouts for a square and their finite-place labels.
A `Sample` certifies height bounds at two lower log scales and a test batch
of high values at the top scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands.Word Real

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
open Incidence.Packets Incidence.Packets.Height _root_.NumberField
open Corner Panel

namespace CP

open ArithmeticGeometry.Langlands

variable {F H : GField} {le : H ≤ F}
variable {bad : Set (FinPlace ℚ)} {B T s : ℝ}
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {X : C} {η : ℝ}
variable (c : Codec E K) (R : Rows (AbsGal ℚ) K)

variable {R}

theorem link_spot {n} (cov : Covers R n F) {a b : Pins F} {i j p}
    (h : Link bad T a b i j p) :
    red n (R.coeff (lift (b.label j) * (lift (a.label i))⁻¹)) = red n (R.coeff p.aFrob) := by
  obtain ⟨g, eg⟩ := h.frob
  rw [(cov (y := g * p.aFrob * g⁻¹) (by rw [map_mul, map_inv, proj, proj,
    ← eg, mul_inv_cancel_right])).coeff,
    R.coeff_comm, inv_mul_cancel_left]

structure Fit {C : Ac.{0}} [Abel C] [Measured C] (X : C) (η T : ℝ) : Prop where
  size : len C X = 1
  pos : 0 < η
  one : η ≤ 1
  fine : rapid T ≤ (η^2)^4

variable (fit : Fit X η T)
variable (Q : Packet le bad B T s X)

namespace Fit
include fit
omit [LengthComplete C]

theorem rap : rapid T ≤ η^4 :=
  fit.fine.trans (pow_le_pow_left₀ (sq_nonneg _) (pow_le_of_le_one fit.pos.le fit.one (by decide)) _)

theorem square {ι : Type} {L : Layout X ι} (h : L.defect (len C) ≤ rapid T) :
    L.Fine (η^2) :=
  ⟨pow_pos fit.pos _, pow_le_one₀ fit.pos.le fit.one, by linarith [fit.size], h.trans fit.fine⟩

def row (r : Row F X) (d : r.lay.defect (len C) ≤ rapid T) : Shop.Row (AbsGal ℚ) X η :=
  { ι := r.I
    lay := r.lay
    g i := lift (r.label i)
    square := fit.square d
    fine := (fit.square d).of_sq fit.pos }

def low (i) := fit.row _ (Q.defect_low i)
def high (i) := fit.row _ (Q.defect_high i)

def span (i j) : Shop.Span (fit.low Q i) (fit.high Q j) :=
  let q := Q.pair i j
  ⟨q.lay, (fit.square q.defect).of_sq fit.pos, q.left.mono fit.rap, q.right.mono fit.rap⟩

theorem replay {c} {w} (houseW : House c R bad w) {n} (cov : Covers R n F) {i j e}
    (he : 0 < rk ((fit.span Q i j).lay.split.block e)) :
    let p := (Q.pair i j).prime e
    |log p.q - (s + i.center T s + j.center T s)| ≤ 5 ∧
    ∃ x : 𝓞 E, (fit.span Q i j).spot R n e = c.red n x ∧ house (x : E) = w p := by
  have h := (Q.pair i j).link e he
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    have z := abs_le.mp (h.log.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg T))))
    constructor <;> linarith [abs_le.mp (Q.slope_low i e.1), abs_le.mp (Q.slope_high j e.2)]
  · obtain ⟨x, eq, hx⟩ := houseW _ h.good
    exact ⟨x, (link_spot cov h).trans (by rw [eq]; exact (global_red ..).eq), hx⟩

variable (R) in
def scene : Shop.Window R X η where
  low := fit.low Q .main
  high := fit.high Q .main
  lf i := fit.low Q (.frame (H.proj (R.frame i)⁻¹))
  hf i := fit.high Q (.frame (H.proj (R.frame i)))
  edge := fit.span Q _ _
  lh _ := fit.span Q _ _
  hl _ := fit.span Q _ _
  both _ _ := fit.span Q _ _

variable {c} {k n a b d : ℕ} {w : FinPlace ℚ → ℝ} {A z L M W : ℝ} {u v : Finset (FinPlace ℚ)}

theorem paid (houseW : House c R bad w) (cov : Covers R n F)
    (L0 : 0 ≤ L) (cost : B * mass v ≤ z)
    {i j} (price : ∀ p ∉ v, |log p.q - (s + i.center T s + j.center T s)| ≤ 5 →
      w p ≤ exp (L + (d-a:ℝ)*log c.base)) :
    Shop.Paid c R (fit.span Q i j) n a d L z := by
  refine ⟨_, (Q.upper i j v).trans cost, fun e hv he => ?_⟩
  obtain ⟨loc, x, eq, hx⟩ := fit.replay Q houseW cov he
  rw [eq]
  exact ⟨_, global_red .., 1, x, one_pos, by simpa using one_le_exp_iff.mpr L0,
    hx.le.trans (price _ hv loc), by simp⟩

theorem good (houseW : House c R bad w) (cov : Covers R n F)
    (coarse : Covers R (k+1) H)
    (frame : ApproxBasis (fun i => R.col (R.frame i)⁻¹) k)
    (L0 : 0 ≤ L) (cost : B * mass v ≤ z)
    (sample : Sample w T s L M W u v)
    (ab : a ≤ b) (bd : b ≤ d) (dn : d ≤ n)
    (lb : M ≤ L + (b-a:ℝ)*log c.base)
    (hd : M ≤ L + (d-b:ℝ)*log c.base) :
    Shop.Good c (fit.scene R Q) k n a b d L z := by
  refine ⟨ab, bd, dn, ⟨_, frame, fun i j => lifted coarse (Q.label_low _ _)⟩,
    ⟨R.frame, by simpa [Function.comp_def] using R.row_frame_left 1 k,
     fun i j => lifted coarse (Q.label_high _ _)⟩,
    fun j => fit.paid Q houseW cov L0 cost (fun p hv loc =>
      (sample.middle p ?_ hv).trans (exp_le_exp.mpr lb)),
    fun i => fit.paid Q houseW cov L0 cost (fun p hv loc =>
      (sample.middle p ?_ hv).trans (exp_le_exp.mpr hd)),
    fun i j => fit.paid Q houseW cov L0 cost (fun p hv loc => ?_)⟩
  · convert loc using 3; simp [Side.center]; ring
  · convert loc using 3; simp [Side.center]; ring
  · simpa using sample.early p (by simpa [Side.center] using loc)

end Fit

/-! Export arithmetic premises. -/

def tail :=
  Module.finrank ℚ E * log (2*(c.C+1)+1) + log (4*c.C+1)

structure Range (n a b d : ℕ) (L M W rate τ : ℝ) : Prop where
  ab : a ≤ b
  bd : b ≤ d
  dn : d ≤ n
  lb : M ≤ L + (b-a:ℝ)*log c.base
  hd : M ≤ L + (d-b:ℝ)*log c.base
  cap : exp (2*W) ≤ c.base^d
  size : c.base^a * exp (2*W) + 4*c.C*c.base^d < c.base^n
  gain : τ ≤ rate * (W - (d-a:ℝ)*log c.base - tail c)

variable {c} {k n a b d : ℕ} {w : FinPlace ℚ → ℝ}
variable {A z L M W τ : ℝ} {u v : Finset (FinPlace ℚ)}

include fit Q

theorem checkpoint [EvalAPI] [BookAPI] (houseW : House c R bad w)
    (cov : Covers R n F) (coarse : Covers R (k+1) H)
    (frame : ApproxBasis (fun i => R.col (R.frame i)⁻¹) k)
    {P : Panel (Tape R n) C D}
    (shelf : Shop.Shelf c R P X k b A η L z)
    (range : Range c n a b d L M W P.rate τ)
    (sample : Sample w T s L M W u v)
    (cost : B * mass v ≤ z) (positive : z ≤ τ) :
    2*(τ-z)*(mass u/B - rapid T) ≤ fee η A (Shop.leak R z) := by
  have an := range.ab.trans shelf.bn
  refine le_trans (mul_le_mul_of_nonneg_left (Q.lower u sample.test)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr positive))) ?_
  refine shelf.bound (fit.good Q houseW cov coarse frame shelf.L0 cost sample range.ab range.bd range.dn
    range.lb range.hd) an (cut := (Q.pair .main .main).prime ⁻¹' u) (fun i hi he => ?_)
  change τ ≤ P.rate * (Tile.word c an).gain (Tile.word c range.dn)
    ((fit.span Q .main .main).spot R n i)
  obtain ⟨_, x, spot, eq⟩ := fit.replay Q houseW cov (i := .main) (j := .main) he
  rw [spot]
  have val : exp W ≤ house (x:E) ∧ house (x:E) ≤ exp (2*W) := by
    rw [eq]; exact sample.large _ hi
  refine range.gain.trans (mul_le_mul_of_nonneg_left ?_ P.rate_nonneg)
  have xp := (exp_pos _).trans_le val.1
  have fee := house_le_gain an range.dn x xp (val.2.trans range.cap)
    ((add_le_add_left (mul_le_mul_of_nonneg_left val.2 (pow_nonneg c.base_pos.le _)) _).trans_lt range.size)
  unfold tail
  linear_combination fee + (le_log_iff_exp_le xp).mpr val.1

end CP
end OAI.NumberTheory.Langlands.WeightMonodromy.LT
