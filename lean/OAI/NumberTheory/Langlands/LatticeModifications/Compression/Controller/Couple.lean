module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller.ControllerLimit
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
import OAI.NumberTheory.Langlands.EN.ReadLine

/-!
# Controller couplings

The controller comparison also applies inside product expressions. We set
up the tools to compare two product expressions on common letters, each
with an averaged factor. We will couple the shift function of one controller
to a pointwise projection of the shift function of the other.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller
open EN Lab _root_.Filter


section

variable {I J R X : Type*} [Finite I] [Finite J] [Finite R]
  [MetricSpace X] [CAT0 X]
  {x : I → X} {y : J → X} {a b : X} {δ : ℝ}

private abbrev IsMean {I : Type*} [Finite I] {X : Type*} [MetricSpace X] (x : I → X) :=
  IsGeoMean Set.finite_univ.toFinset (fun _ => 1) x

private lemma couple_mean (h : IsMean x a) (j : IsMean y b) (e : I ≃ J × R)
    (bound : ∀ i, dist (x i) (y (e i).1) ≤ δ) :
    dist a b ≤ δ := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite R
  unfold IsMean at *
  rw [Set.Finite.toFinset_eq_toFinset, Set.toFinset_univ] at h j
  have en (u) : geoEnergy Finset.univ (fun _ => 1) (fun i => y (e i).1) u =
      ∑ _r : R, geoEnergy Finset.univ (fun _ => 1) y u := by
    unfold geoEnergy
    rw [← Fintype.sum_prod_type (fun rj : R × J => 1 * dist u (y rj.2) ^ 2)]
    exact Fintype.sum_equiv (e.trans (.prodComm ..)) _ _ (fun _ => rfl)
  have k := h.dist_le (isGeoMean_of_min (p := b) (x := fun i => y (e i).1)
    h.weights (fun u => by rw [en, en]; exact Finset.sum_le_sum fun _ _ => j.min u))
  apply (mul_le_mul_iff_right₀ h.weights.pos).mp
  refine k.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) zero_le_one

end


variable {H : Geo finiteKit} {M : Lab finiteKit} {δ : ℝ}
variable (T : ℝ) (A B : ALab finiteKit)

/-- Pointwise projection coupling. -/
lemma couple [Split H] (x : State H A.lab) (y : State H B.lab)
    (p : Piece A.lab B.lab)
    (f : Context H A.lab M) (g : Context H B.lab M)
    (h : ∀ C i, dist (f.lift C (orbit A T x C i)) (g.lift C (orbit B T y C (p ∘ i))) ≤ δ) :
    dist (f.app (average A T x)) (g.app (average B T y)) ≤ δ := by
  refine le_of_tendsto' (((tracks_center A T x).lift f).dist ((tracks_center B T y).lift g)) ?_
  intro C
  let e := ((Equiv.refl C).arrowCongr p.coord.toEquiv).trans (.arrowProdEquivProdArrow ..)
  exact couple_mean ((orbit_mean A T x C).map (f.isometry_lift C))
    ((orbit_mean B T y C).map (g.isometry_lift C)) e (h C)


variable (x : State H A.lab) (y : State H M) (C : Lab finiteKit)

/-- A shift controlled by external letters. -/
def drift (δ : M → A) : Gate (A.lab.prod M) (A.lab.prod M) :=
  ((Shift.reg A).onFst M).byMap ⟨fun a => δ a.2, trivial⟩ (fun _ _ => rfl)

lemma drift_apply (δ : M → A) (a) :
    drift A δ a = (a.1 + δ a.2, a.2) := rfl

lemma drift_le [Split H] (δ : M → A) :
    displacement (drift A δ) (average A T x ⊗ₑ y) ≤ displacement (drift A δ) (x ⊗ₑ y) := by
  let f := Context.right A.lab y
  let g := drift A δ
  refine orbit_le T A x (f.trans (.gate _ g)) f ?_
  intro C i
  let e := (Gate.refl C).prod g
  let u := Gate.assoc C A.lab M
  let d := u.symm.trans (((op A C i).prod (.refl M)).trans u)
  change dist (push e (f.lift C (orbit ..))) (f.lift C (orbit ..)) ≤ _
  have hd : f.lift C (orbit A T x C i) =
      push d (anchor H C T ⊗ₑ (x ⊗ₑ y)) := by
    rw [← push_assoc]
    unfold d
    rw [push_trans, push_symm_push, push_trans, push_prod, push_refl]
    rfl
  have he : d.trans e = e.trans d := Gate.ext fun a =>
    Prod.ext rfl (Prod.ext (add_right_comm (a.2.1 : A) (i a.1) (δ a.2.2)) rfl)
  rw [hd, ← push_trans, he, push_trans, dist_push, push_prod, push_refl, dist_tens_tens_left]

  exact le_rfl

variable (p : Piece A.lab M)

/-- Controller reading, shifted by subtracting i(controller). -/
def reading (i : C → A) : Piece (C.prod A.lab) (C.prod M) :=
  ((Piece.all C).prod p).pull (op A C i).symm

lemma reading_apply (i : C → A) (a) :
    reading A C p i a = (a.1, p (a.2 - i a.1)) := by rw [sub_eq_add_neg]; rfl

lemma orbit_read (i : C → A) :
    orbit A T (readLine H p T) C i = readLine H (reading A C p i) T := by
  rw [reading, readLine_pull, readLine_prod, readLine_all]; rfl

lemma read_gate {L N : Lab finiteKit}
    (e : Gate L N) (q : Piece L M) :
    push e (readLine H q T) = readLine H (q.pull e.symm) T :=
  (readLine_pull H q e.symm T).symm

lemma read_cold {L : Lab finiteKit} (q : Piece L M) :
    readLine H q T ⊗ₑ (0 : State H C) = readLine H (q.comp (.fst L C)) T := by
  rw [readLine_comp]; exact (push_refl _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller
