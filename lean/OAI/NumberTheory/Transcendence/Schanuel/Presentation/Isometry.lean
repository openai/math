module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorEstimate

/-!
# Shifted lattice isometry with a fixed generator
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice
variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}

variable [Sound] {R S : Reg ι}

namespace Rep

lemma prodR_inf_right (p : Rep W R.bulk R) (q s : Rep W S.bulk S) :
    (p.prodR (q.guardAlong s 1)).lat = (p.prodR q).lat ⊓ (p.prodR s).lat := by
  have eq : (S.prod R).bulk = (R.prod S).bulk := by
    rw [S.bulk_prod, R.bulk_prod]
    ext; simp [mul_comm]
  have r := Pace.fits_of_eq (P := W.toPace) eq
  let M : Mats (S.prod R) (R.prod S) := fun i => (Equiv.prodComm (R i) (S i)).pmat ℂ
  have swap (x : Lat W (R.prod S).bulk (R.prod S)) (q : Rep W S.bulk S) :
      x ≤ (p.prodR q).lat ↔ x.Arrow ((q.prodR p).rescale r).lat M := by
    have a (i : ι) : ((p.prodR q).pp i).Track (((q.prodR p).rescale r).pp i)
        (.prodComm _ _) := PP.track_swap _ _
    refine ⟨(lit_track a).lat_arrow.pre, fun h => ?_⟩
    simpa only [M, Equiv.pmat_symm_mul] using! ((lit_track (fun i => (a i).symm)).lat_arrow.comp h)

  have left (d : Bulk ι) (he : (S.prod R).bulk = d) :
      let t := Pace.fits_of_eq (P := W.toPace) he
      (((q.guardAlong s 1).prodR p).rescale t).lat =
        ((q.prodR p).rescale t).lat ⊓ ((s.prodR p).rescale t).lat := by
    subst d
    exact prodR_inf ..
  apply eq_of_forall_le_iff
  intro x
  rw [le_inf_iff, swap, swap x q, swap x s, left _ eq, Lat.arrow_inf]

lemma prodR_shift_right (p : Rep W R.bulk R) (q : Rep W S.bulk S) (c : ℝ) :
    (q.prodR (p.shift c)).lat = ShiftedLattice.shift (q.prodR p).lat c := by
  rw [Lat.shift_eq]
  let I : Mats (S.prod R) (S.prod R) := fun i => dilation (W.t i) (-c) _
  have fwd : p.Lit (p.shift c) (fun i => dilation (W.t i) c _) := p.lit_push ..
  have bwd : (p.shift c).Lit p (fun i => dilation (W.t i) (-c) _) := by
    rw [shift, push_lit]
    simpa only [dilation_comp, add_neg_cancel, dilation_zero] using! lit_one p
  have e a i :
      (1 : Matrix (S i) _ ℂ) ⊗ₖ dilation (W.t i) a (R i) =
      dilation (W.t i) a ((S.prod R) i) := by
    simp [dilation, kronecker_smul]
  refine le_antisymm ?_ (Lat.push_le.mpr ?_)
  · have b : (q.prodR (p.shift c)).lat.Arrow (q.prodR p).lat I := by
      simpa only [e] using!
        ((bwd.prod_right q).rescale (Pace.fits_of_eq (S.bulk_prod R).symm)).lat_arrow
    simpa only [I, dilation_comp, neg_add_cancel, dilation_zero] using!
      ((q.prodR p).lat.arrow_push _ _ (fun i => Surj.dilation (W.t i) c _)).comp b
  · simpa only [e] using!
      ((fwd.prod_right q).rescale (Pace.fits_of_eq (S.bulk_prod R).symm)).lat_arrow

variable [HasInterchange]

lemma call_prodR_gen_left (g : ∀ i, Gen (R i)) (q q' : Rep W S.bulk S) {hs hr} :
    call ((@ofGen ι W R.bulk R.toFrame g hs hr).prodR (R := R) q).lat
        ((@ofGen ι W R.bulk R.toFrame g hs hr).prodR (R := R) q').lat =
      call q.lat q'.lat := by
  ext s
  simp only [call, gap_eq_inf]
  rw [← prodR_shift_right, ← prodR_inf_right,
    (accurate_gen_left ..).vol_prodR, (accurate_gen_left ..).vol_prodR,
    guardAlong_lat, Lat.guardAlong_one, shift_lat, add_sub_add_left_eq_sub]

lemma call_prodR_gen_right (p p' : Rep W R.bulk R) (g : ∀ i, Gen (S i)) {hs hr} :
    call (p.prodR (S := S) (@ofGen ι W S.bulk S.toFrame g hs hr)).lat
        (p'.prodR (S := S) (@ofGen ι W S.bulk S.toFrame g hs hr)).lat =
      call p.lat p'.lat := by
  ext s
  simp only [call, gap_eq_inf]
  rw [← prodR_shift, ← prodR_inf,
    (accurate_gen_right ..).vol_prodR, (accurate_gen_right ..).vol_prodR,
    guardAlong_lat, Lat.guardAlong_one, shift_lat, add_sub_add_right_eq_sub]
