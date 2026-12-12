module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Subquotient

/-!
# Shifted lattice bound for tensors

A common sub-presentation, so even a **one-sided** volume
bound on the product suffices to control gaps. Calls between tensors
are bounded by the sum of calls. These bounds are enough for metric
component membership, before knowing isometry with one input fixed.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

variable [Sound]

namespace Rep

lemma lit_prodR {p p' : Rep W R.bulk R} {q q' : Rep W S.bulk S}
    (h : p.Lit p' 1) (k : q.Lit q' 1) :
    (p.prodR q).Lit (p'.prodR q') 1 := by
  change (p.prod q).Lit (p'.prod q') 1
  simpa using! h.prod k

omit [Sound] in
private lemma dial (a b t : ℝ) (X Y : Type) [DecidableEq X] [DecidableEq Y] :
    dilation t a X ⊗ₖ dilation t b Y = dilation t (a+b) (X × Y) := by
  simp only [dilation, smul_kronecker, kronecker_smul, smul_smul,
    one_kronecker_one, add_div, Real.exp_add, Complex.ofReal_mul]
  rw [mul_comm]

private lemma lit_reverse (p : Rep W d X) (a : ℝ) :
    (p.shift a).Lit p (fun i => dilation (W.t i) (-a) _) := by
  rw [shift, push_lit]
  simpa only [dilation_comp, add_neg_cancel, dilation_zero] using! lit_one p

lemma lit_shift_prodR (p : Rep W R.bulk R) (q : Rep W S.bulk S) (a b : ℝ) :
    ((p.shift a).prodR (q.shift b)).Lit ((p.prodR q).shift (a+b)) 1 := by
  have h : ((p.shift a).prodR (q.shift b)).Lit (p.prodR q)
      (fun i => dilation (W.t i) (-a + -b) _) := by
    simpa only [dial] using! (lit_reverse p a).prod (lit_reverse q b)
  have k := (lit_push (p.prodR q) _ _
    (fun i => Surj.dilation (W.t i) (a+b) _)).comp h
  simpa only [dilation_comp, ← neg_add, neg_add_cancel, dilation_zero] using! k

variable [HasInterchange]

lemma le_vol_prodR (p : Rep W R.bulk R) (q : Rep W S.bulk S) :
    ShiftedLattice.vol p.lat + ShiftedLattice.vol q.lat ≤ ShiftedLattice.vol (p.prodR q).lat := by
  rw [vol_lat,vol_lat,vol_lat]
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      p.vol + q.vol ≤ ((p.prod q).rescale (Pace.fits_of_eq h)).vol from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  simpa only [cross_reg] using! le_vol_prod p q

lemma call_prodR_le (p : Rep W R.bulk R) (q : Rep W S.bulk S)
    {p' : Rep W R.bulk R} {q' : Rep W S.bulk S}
    (h : p'.Accurate q') (a b : ℝ) :
    ShiftedLattice.call (p.prodR q).lat (p'.prodR q').lat (a+b) ≤
      ShiftedLattice.call p.lat p'.lat a + ShiftedLattice.call q.lat q'.lat b := by
  simp only [ShiftedLattice.call, ShiftedLattice.gap_eq_inf]
  rw [h.vol_prodR, sub_add_sub_comm]
  apply sub_le_sub_left
  rw [← shift_lat, ← shift_lat, ← shift_lat,
    ← Lat.guardAlong_one p'.lat, ← Lat.guardAlong_one q'.lat,
    ← guardAlong_lat, ← guardAlong_lat]
  apply le_trans (le_vol_prodR ..)
  refine ShiftedLattice.vol_mono (le_inf ?_ ?_)
  · exact (lit_prodR (guardAlong_lit_left ..) (guardAlong_lit_left ..)).lat_le
  · exact ((lit_prodR (guardAlong_lit_right ..) (guardAlong_lit_right ..)).post
      (lit_shift_prodR ..)).lat_le
