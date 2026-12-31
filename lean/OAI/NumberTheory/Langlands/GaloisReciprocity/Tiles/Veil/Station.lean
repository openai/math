module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Temperature
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Cancel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Snap
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hot
import OAI.NumberTheory.Langlands.ConeContraction

/-! Static station estimates from Fano, prediction and exact cancellation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil

open ArithmeticGeometry.Langlands.Pack Real
open scoped Fin.CommRing

variable {S : Static} {C : Climate S}
    {K : Type} [NormedField K] {a : Pad K} [NeZero a.radix] {Core : Alphabet}
    (hc : C.Valid) (ha : a.Valid)
    {base : PhaseBase K} {s : K} {t : Fin a.digits → K}
include hc ha

private lemma cold (v : Port (Word a) Core) (k : ℕ) (f : Phase a Core) :
    -(1 / a.layers : ℝ) +
      pairing (C.tag ((tail a k).trans (all v)).piece.compl.port (temp a)) (high C f)
      ≤ pairing (low C v k) (high C f) := by
  let r := (tail a k).trans (all v)
  have eqn : low C v k = C.thermal _ (-temp a) + C.tag r.piece.compl.port (temp a) := by
    simpa [low, r, Port.piece_port] using hc.tag_via_compl r.piece (-temp a)
  have heat : pairing (C.thermal _ (-temp a)) (high C f) = -(1 / a.layers : ℝ) := by
    rw [pairing_comm, high, hc.pairing_tag_thermal, row_log,
      mul_neg, neg_mul, ← pow_two, row_scale ha]
  rw [eqn, ← heat, ← Score2.coneAdd_eq]
  exact pairing_coneAdd_ge ..

variable [EN.PredictionResults]

lemma worst (v : Port (Word a) Core) (k : ℕ) (f : Phase a Core) :
    -(1 / a.layers : ℝ) ≤ pairing (low C v k) (high C f) :=
  (le_add_of_nonneg_right (positive_hot hc _ _ (temp_nonneg a) (temp_nonneg a))).trans
    (cold hc ha v k f)

variable {v : Port (Word a) Core} {f : Phase a Core}

lemma displaced (forw : Forwards v f base s t) {k : ℕ}
    (h : a.stops base s t k) :
    -(24 * exp (-a.margin/4)) ≤ pairing (low C v k) (high C f) := by
  obtain ⟨g,near,read⟩ := snap_stops ha forw h
  let p := ((tail a k).trans (all v)).piece.compl.port
  let pred := fun b => (send g).get (p.put Classical.ofNonempty b)
  have eqn x : pred (p.get x) = (send g).get x := by
    apply read
    rw [Port.orbit_iff_compl, ← EN.Piece.get_port, ← EN.Piece.get_port]
    exact p.get_put ..
  have e := near.entropy ha
  simp_rw [←eqn] at e
  apply le_trans _ (cold hc ha ..)
  apply le_trans _ (add_le_add le_rfl
    (predict_hot hc p _ (temp_nonneg a) (temp_nonneg a) pred e))
  rw [row_log, ←row_scale ha]
  exact le_of_eq (by linear_combination (24 * exp (-a.margin/4)) * temp_scale ha)

lemma station (forw : Forwards v f base s t) {k : Fin a.layers}
    (h : a.reads base s t k) :
    dist (low C v k + high C f) (low C v (k.val + 1)) ^ 2 ≤ 48 * exp (-a.margin/4) := by
  obtain ⟨g,near,e,read⟩ := snap_reads ha forw h
  rw [←exact_step hc v k g e read]
  have d := dist_coneAdd_le (low C v k) (high C f) (low C v k) (high C g)
  rw [Score2.coneAdd_eq, Score2.coneAdd_eq, dist_self, zero_add] at d
  apply (pow_le_pow_left₀ dist_nonneg d 2).trans
  apply (predict_near hc (send g) (send f) (temp_nonneg a) id rfl (near.entropy ha)).trans
  exact le_of_eq (by linear_combination (48 * exp (-a.margin/4)) * temp_scale ha)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil
