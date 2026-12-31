module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Play
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Detector
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Spread
import OAI.NumberTheory.Langlands.Grading.Copies
import OAI.NumberTheory.Langlands.TraceSample

/-!
# Setting up the incidence diagram

Fixing a scene at level n. Place the high frame early. Assign
the token cells to successive early and one final (possibly
late) shift, so they line up at the joint layout after grading.

`Venue.fixed` and `Venue.moving` have no reference to any panel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open Word Real Vertical

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable (c : Codec E K) (R : Rows (AbsGal F) K) (v : FinPlace F)

abbrev board := galBoard R.Congr {v}

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}

structure Venue (k n : ℕ) (d η ε y L : ℝ) (X : C) where
  scene : Scene (board R v) (k+1) d n (len C) X
  single : scene.Single
  basis : ApproxBasis (fun a => R.col (R.frame a)⁻¹) k
  pos : 0 < d
  small : err n ≤ η^8
  eta : 0 < η
  one : η ≤ 1
  tee (i : ℕ) (hi : i ≤ lag R v.aFrob) :
    y+i*log v.q ∈ window n ∧
    ∃ α, err n + d * α ≤ ε ∧ Season c (scan R) (y+i*log v.q) d L L α

variable {c R v}

lemma missingMass_narrow (U : Set (FinPlace F)) {z w y d : ℝ} (h : |y-z| + d ≤ w) :
    missingMass U y d ≤ missingMass U z w := by
  rw [missingMass_eq_sum, missingMass_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => div_nonneg
    (log_nonneg (by exact_mod_cast v.one_lt_q.le)) (by positivity))
  intro v hv
  obtain ⟨⟨_, _⟩, he⟩ := mem_missingWindow.mp hv
  exact mem_missingWindow.mpr ⟨⟨by linarith [neg_le_abs (y-z)],
    by linarith [le_abs_self (y-z)]⟩, he⟩

lemma Season.narrow {f : FinPlace F → K} {z w y d a l m : ℝ}
    (s : Season c f z w a l m) (h : |y-z| + d ≤ w) : Season c f y d a l m := by
  obtain ⟨U, mass, budget⟩ := s
  exact ⟨U, (missingMass_narrow U h).trans mass, fun v hv he ht =>
    budget v hv he ((abs_sub_le _ y _).trans (by linarith))⟩

variable {k n : ℕ} {d η ε δ y L H : ℝ}

lemma Warm.tee {M : ℝ} {b} (w : Warm c (scan R) M n b y L)
    (hd : 0 < d) (hc : lag R v.aFrob * log v.q + d ≤ M) (loss : err n + d * (1/M) ≤ ε)
    (i : ℕ) (hi : i ≤ lag R v.aFrob) :
    y+i*log v.q ∈ window n ∧
    ∃ α, err n + d * α ≤ ε ∧ Season c (scan R) (y+i*log v.q) d L L α := by
  have : 0 ≤ log v.q := log_nonneg (by exact_mod_cast v.one_lt_q.le)
  have h : i * log v.q ≤ lag R v.aFrob * log v.q := by gcongr
  exact ⟨⟨w.low.trans (le_add_of_nonneg_right (by positivity)), by linarith [w.high]⟩,
    _, loss, w.start.narrow (by rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]; linarith)⟩

namespace Venue

variable (V : Venue c R v k n d η ε y L X)
include V

private abbrev label (g : AbsGal F) (i : V.scene.I) := g * V.scene.t i

private abbrev Hit (z : ℝ) (g h : AbsGal F) (H fee : ℝ) : Prop :=
  Coupled c R n η (V.scene.low g) (V.scene.high v z h).layout
    (V.label g) (V.label h) L H fee

private lemma fine {ι : Type} {W : Layout X ι} (h : W.defect (len C) ≤ err n) :
    W.Fine (η^2) :=
  ⟨pow_pos V.eta _, pow_le_one₀ V.eta.le V.one, by rw [V.scene.length]; norm_num,
    by rw [← pow_mul]; exact h.trans V.small⟩

private lemma err4 : err n ≤ η^4 :=
  V.small.trans (pow_le_pow_of_le_one V.eta.le V.one (by decide))

private lemma grouped {D : AbsGal F → R.ι → K} {g}
    (h : ApproxBasis (D ∘ g) k) :
    Placed R k D (fun a => V.label (g a)) := by
  refine ⟨_, h, fun a i => ?_⟩
  have e : R.Congr (k+1) (V.scene.t i) 1 := V.scene.coarse i
  simpa using e.mul_left (g a)

private lemma hit_of_spots {z fee} {g h} {U : Set (FinPlace F)}
    (budget : ∀ w ∈ U, w.q = w.p.val → |log w.q - z| ≤ d → Cheap c (scan R w) L H)
    (s : V.scene.Spots v z g h U fee) :
    V.Hit z g h H fee := by
  obtain ⟨W, b, r, t, bad⟩ := s
  refine ⟨W, _, (V.fine b).of_sq V.eta, r.mono V.err4, t.mono V.err4, bad, ?_⟩
  rintro i ⟨w, hw, e, a, σ, conj, cc⟩
  refine ⟨_, ?_, budget w hw e a⟩
  change R.Congr _ _ _ at cc
  change IsConj w.aFrob σ at conj
  obtain ⟨x, rfl⟩ := isConj_iff.mp conj
  have eq : R.coeff (x * w.aFrob * x⁻¹) = R.coeff w.aFrob := by
    rw [R.coeff_comm, inv_mul_cancel_left]
  rw [cc.coeff, eq]
  exact red_self (R.norm_coeff_le _)

omit V in
private lemma test : v ∈ (board R v).tests := Set.mem_singleton v

private lemma early_hit (i : ℕ) (hi : i ≤ lag R v.aFrob) (g h) :
    V.Hit (y+i*log v.q) g h L ε := by
  obtain ⟨hz, α, fee, U, miss, budget⟩ := V.tee i hi
  obtain ⟨W, b, r, t, bad⟩ := V.scene.edge test hz g h
  exact V.hit_of_spots budget ⟨W, b, r, t, (bad U).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left miss V.pos.le)).trans fee)⟩

local notation "I" => Option (Fin (lag R v.aFrob))

private lemma build (j : ℕ) (latest : y+j*log v.q ∈ window n)
    (g : AbsGal F) (fee : R.ι → ℝ)
    (sum : (∑ a, fee a) ≤ Fintype.card R.ι * (ε + δ))
    (hit : ∀ a, V.Hit (y+j*log v.q) (R.frame a)⁻¹ g H (fee a)) :
    Nonempty (Diagram c R v.aFrob X k n j η ε δ L H) := by
  obtain ⟨A, matchA⟩ := V.single v test v.aFrob (IsConj.refl _)
  have hy : y ∈ window n := by simpa using (V.tee 0 (by exact Nat.zero_le _)).1
  let z (i : I) := y + step j i * log v.q
  let h := (v.aFrob^j)⁻¹ * g
  let h' (i : I) := v.aFrob^step j i * h
  have hz (i) : z i ∈ window n := by
    cases i with
    | none => exact latest
    | some i => exact (V.tee i i.isLt.le).1
  exact ⟨{
    lenX := V.scene.length
    ι := V.scene.I
    height := A.height
    grade := A.grade
    g a := V.label (R.frame a)⁻¹
    col := V.grouped V.basis
    slot a := V.scene.low (R.frame a)⁻¹
    fine a := V.fine (V.scene.low_defect _)
    u a := V.label (R.frame a)
    row := V.grouped (by simpa [Function.comp_def] using R.row_frame_left 1 k)
    line a := V.scene.high v y (R.frame a)
    line' a := A.view y (R.frame a)
    reads a := (A.copies hy _).mono V.err4
    lane a l := by simpa using V.early_hit 0 (Nat.zero_le _) (R.frame a)⁻¹ (R.frame l)
    h := V.label h
    cell i := V.scene.high v (z i) (h' i)
    cell' i := A.view (z i) (h' i)
    lifts i := (A.copies (hz i) _).mono V.err4
    joint := A.view y h
    aligned i := (matchA (step j i) hy (hz i) h).mono V.err4
    fee i a := i.elim (fee a) (fun _ => ε)
    fee_sum i := by cases i with
      | none => exact sum
      | some => simp
    token a i := by
      rw [show (fun l => v.aFrob ^ step j i * V.label h l) = V.label (h' i)
        from funext (fun _ => (mul_assoc ..).symm)]
      cases i with
      | none =>
        rw [show h' none = g from mul_inv_cancel_left _ _]
        exact hit a
      | some i => exact V.early_hit i i.isLt.le _ _
  }⟩

lemma fixed (hδ : 0 ≤ δ) (j : ℕ) (hj : j ≤ lag R v.aFrob) :
    Nonempty (Diagram c R v.aFrob X k n j η ε δ L L) :=
  V.build j (V.tee j hj).1 1 (fun _ => ε)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (fun _ => V.early_hit j hj _ _)

lemma moving {t w D} (spread : V.scene.Spread D ε)
    (hδ : 0 ≤ δ) (hle : δ ≤ 1) (hw : D ≤ w) (ht : y+w ≤ t) (hn : t+w ≤ n)
    (season : Season c (scan R) t w L H (δ * (2*w))) :
    ∃ j : ℕ, |y+j*log v.q - t| ≤ w ∧ Nonempty (Diagram c R v.aFrob X k n j η ε δ L H) := by
  obtain ⟨U, miss, budget⟩ := season
  have hy : y ∈ window n := by simpa using (V.tee 0 (Nat.zero_le _)).1
  obtain ⟨j, g, f, hz, total, spots⟩ := spread test hy hw ht hn hδ hle miss (fun a => (R.frame a)⁻¹)
  change |y+j*log v.q - t| + d ≤ w at hz
  have hw' := (le_add_of_nonneg_right V.pos.le).trans hz
  refine ⟨j, hw', V.build j ⟨hy.1.trans ?_, ?_⟩ g f (by rwa [add_comm]) ?_⟩
  · linarith [(abs_le.mp hw').1]
  · linarith [(abs_le.mp hw').2]
  · exact fun a => V.hit_of_spots (fun p hp e h =>
      budget p hp e ((abs_sub_le _ _ _).trans (by linarith))) (spots a)

end Venue

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
