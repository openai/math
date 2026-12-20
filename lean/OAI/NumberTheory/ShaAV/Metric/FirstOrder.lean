module
public import OAI.NumberTheory.ShaAV.Metric.Input
public import OAI.NumberTheory.ShaAV.Metric.Aff
import OAI.NumberTheory.ShaAV.Metric.Mixed

/-!
# First-order estimates at good places

The group law is given by integral polynomials. On a chordal ball about
the identity the affine displacement is additive up to quadratic error:
to see this, estimate the mixed difference over the rectangle formed
by 0,x in the first argument and 0,y in the second.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.AV.MetricInput

variable {X : AV} [X.Standard] {w : World} [Mist.Ultra w.v]
  (h : X.MetricInput w 1)
include h

omit [Mist.Ultra w.v] in
lemma size_zero : X.size w 0 = 1 := by
  have e := h.dupBounds 0
  rw [mulRatio, X.normer_zero, smul_zero, show (2 : ℤ).natAbs ^ 2 = 4 from rfl] at e
  mist only [e]

private abbrev i (X : AV) := X.lead 0

omit [Mist.Ultra w.v] in
private lemma peak_zero : X.Peak w 0 (i X) := by
  simp [PV.Peak, i, h.size_zero]

private lemma peak {x : X} (hx : X.chord w x 0 < 1) : X.Peak w x (i X) :=
  h.peak_zero.of_chord_lt_one (by rwa [X.chord_comm])

omit [X.Standard] in
lemma chord_nsmul_zero_le (n : ℕ) (x : X) :
    X.chord w (n • x) 0 ≤ X.chord w x 0 := by
  simpa [h.gap_eq] using X.gap_nsmul w n x 0

open Mixed

variable {r : ℝ}

private lemma small (hr : r < 1) (x : Bool × Bool → X)
    (hx : ∀ p, X.chord w (x p) 0 ≤ r)
    (hx0 : x (false,false) = 0) (k : X.ι) :
    Small w r (fun p => X.aff (x p) (i X) k) where
  base p := (h.peak ((hx p).trans_lt hr)).aff_le k
  close p := by
    rw [hx0]
    have he := (h.peak ((hx p).trans_lt hr)).aff_sub_eq h.peak_zero
    exact (w.le_sup (X.aff (x p) (i X) - X.aff 0 (i X)) k).trans (he.le.trans (hx p))

/-- Mixed estimates are preserved by addition. -/
private lemma flat_add (hr : r < 1) (x y : Bool × Bool → X)
    (hx : ∀ p, X.chord w (x p) 0 ≤ r) (hy : ∀ p, X.chord w (y p) 0 ≤ r)
    (hx0 : x (false,false) = 0) (hy0 : y (false,false) = 0)
    (fx : ∀ k, Flat w r (fun p => X.aff (x p) (i X) k))
    (fy : ∀ k, Flat w r (fun p => X.aff (y p) (i X) k)) (k : X.ι) :
    Flat w r (fun p => X.aff (x p + y p) (i X) k) := by
  have hr0 : 0 ≤ r := (X.chord_nonneg ..).trans (hx (false,false))
  have hs (p) : X.chord w (x p + y p) 0 ≤ r := by
    have e := h.add (x p) (y p) 0 0
    rw [add_zero, one_mul] at e
    exact e.trans (max_le (hx p) (hy p))
  let c p := (X.coord (x p) (i X))⁻¹ * (X.coord (y p) (i X))⁻¹
  let z p := c p • (X.prod X).coord (x p, y p)
  have hz (j) : Flat w r (fun p => z p j) := by
    obtain ⟨⟨j,l⟩, rfl⟩ := toLex.surjective j
    have e : (fun p => z p (toLex (j,l))) =
        (fun p => X.aff (x p) (i X) j) * (fun p => X.aff (y p) (i X) l) := by
      funext p
      change c p * (X.coord (x p) j * X.coord (y p) l) = X.aff _ _ _ * X.aff _ _ _
      unfold c PV.aff; ring
    rw [e]; exact (fx j).mul (fy l)
  let g (j : X.ι) : Quad := fun p => (X.addPoly j (i X)).eval (z p)
  have fg j : Flat w r (g j) := flat_eval hr0 _ (h.addPoly j (i X)) z hz
  have eg j p : g j p =
      c p ^ 2 * (X.para (x p) (y p) *
        X.coord (x p + y p) j * X.coord (x p - y p) (i X)) := by
    dsimp only [g, z]
    rw [(X.addPoly_homogeneous ..).eval_smul, X.addPoly_eval]
  have hu : w.v (g (i X) (false,false)) = 1 := by simp [eg, c, i, hx0, hy0]
  refine (h.small hr (fun p => x p + y p) hs (by simp [hx0, hy0]) k).cancel
    (fg (i X)) hu ?_
  have e : (fun p => X.aff (x p + y p) (i X) k) * g (i X) = g k := by
    funext p
    have hn := (h.peak ((hs p).trans_lt hr)).ne
    rw [Pi.mul_apply, eg, eg, PV.aff]
    field_simp
  rw [e]
  exact fg k

private abbrev disp (X : AV) (x : X) := X.aff x (i X) - X.aff 0 (i X)

private lemma disp_norm {x : X} (hx : X.chord w x 0 < 1) :
    w.sup (disp X x) = X.chord w x 0 :=
  (h.peak hx).aff_sub_eq h.peak_zero

private lemma disp_add (hr : r < 1) {x y : X}
    (hx : X.chord w x 0 ≤ r) (hy : X.chord w y 0 ≤ r) :
    w.sup (disp X (x+y) - (disp X x + disp X y)) ≤ r ^ 2 := by
  refine w.sup_le (sq_nonneg _) fun k => ?_
  let u (p : Bool × Bool) := if p.1 then x else 0
  let v (p : Bool × Bool) := if p.2 then y else 0
  have hr0 : 0 ≤ r := (X.chord_nonneg ..).trans hx
  have hu (p) : X.chord w (u p) 0 ≤ r := by unfold u; split; exact hx; simpa
  have hv (p) : X.chord w (v p) 0 ≤ r := by unfold v; split; exact hy; simpa
  have fu (l) : Flat w r (fun p => X.aff (u p) (i X) l) :=
    ⟨h.small hr u hu rfl l, by simpa [diff,u] using sq_nonneg r⟩
  have fv (l) : Flat w r (fun p => X.aff (v p) (i X) l) := by
    refine ⟨h.small hr v hv rfl l, ?_⟩
    simpa [diff,v] using sq_nonneg r
  refine le_trans ?_ (h.flat_add hr u v hu hv rfl rfl fu fv k).mixed
  apply le_of_eq
  congr 1
  simp [disp, diff, u, v]
  ring

private lemma disp_nsmul (n : ℕ) {x : X} (hx : X.chord w x 0 < 1) :
    w.sup (disp X (n • x) - (n:ℂ) • disp X x) ≤ X.chord w x 0 ^ 2 := by
  induction n with
  | zero => simpa [disp] using sq_nonneg (X.chord w x 0)
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_smul, one_smul,
      show ∀ a b c d : X.ι → ℂ, a - (b+c) = (a-(d+c)) + (d-b) by intros; abel]
    exact (w.sup_add_ultra ..).trans
      (max_le (h.disp_add hx (h.chord_nsmul_zero_le n x) le_rfl) ih)

lemma chord_nsmul_zero (n : ℕ) (hn : w.v n = 1) {x : X} (hx : X.chord w x 0 < 1) :
    X.chord w (n • x) 0 = X.chord w x 0 := by
  mist only [h.disp_nsmul n hx, h.disp_norm hx,
    h.disp_norm ((h.chord_nsmul_zero_le n x).trans_lt hx), hn, hx]

lemma chord_nsmul_zero_contraction (n : ℕ) {x : X} (hx : X.chord w x 0 < 1) :
    X.chord w (n • x) 0 ≤ max (w.v n) (X.chord w x 0) * X.chord w x 0 := by
  mist only [h.disp_nsmul n hx, h.disp_norm hx,
    h.disp_norm ((h.chord_nsmul_zero_le n x).trans_lt hx)]

end SAV.AV.MetricInput
