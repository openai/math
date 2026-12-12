module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.SubmoduleReading
import OAI.LinearAlgebra.SmithCoordinates
import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ApproximateEquivalence

/-!
# Construction of submodule measurement charts

Use Smith coordinates to split binary labels according to the cyclic factors of a
modular submodule. A matching turns the approximate splitting into an exact chart with
the prescribed measurement and volume.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory (rescaleZMod)
open OAI.LinearAlgebra (SmithCoordinates)
noncomputable section
namespace SplitProof

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth
open LimitState
open scoped Alphabet

variable {ι I : Type}

abbrev Box (c : I → ℕ) := ∀ j, ZMod (c j) × ZMod (c j)

def resize {c : I → ℕ} (d : I → ℕ) (x : Box c) : Box d :=
  fun j ↦ (rescaleZMod _ (x j).1, rescaleZMod _ (x j).2)

section

variable {s : Scale ι} (h : Tendsto s.weight s.U (𝓝 0))
  [Finite I] (c d : ι → I → ℕ) [∀ i j, NeZero (c i j)]

include h

lemma quasi_resize :
    s.QuasiAdditive (fun i (x : Box (c i)) ↦ resize (d i) x) :=
  Scale.QuasiAdditive.pi fun j ↦
    have a := quasi_rescaleZMod h (fun i ↦ c i j) (fun i ↦ d i j)
    have b : s.QuasiAdditive (fun i (x : Box (c i)) ↦ x j) := Scale.QuasiAdditive.proj j
    (a.comp (Scale.QuasiAdditive.fst.comp b)).pair (a.comp (Scale.QuasiAdditive.snd.comp b))

lemma near_resize [∀ i j, NeZero (d i j)] (K : ℕ) (le : ∀ i j, c i j ≤ K * d i j) :
    s.Near (fun i (x : Box (c i)) ↦ resize (c i) (resize (d i) x)) (fun _ x ↦ x) :=
  Scale.Near.pi fun j ↦
    have a := near_rescaleZMod_rescaleZMod h (fun i ↦ c i j) (fun i ↦ d i j) K (fun i ↦ le i j)
    (a.comp_right (fun i (x : Box (c i)) ↦ (x j).1)).pair
      (a.comp_right (fun i (x : Box (c i)) ↦ (x j).2))

end

variable {L : ℕ} [Fintype I] [DecidableEq I]

abbrev modulus (L w : ℕ) (_ : I) : ℕ := L ^ depth L w

abbrev Data (L w : ℕ) (I : Type) [Fintype I] [DecidableEq I] := SmithCoordinates (L ^ depth L w) I

namespace Data

section
variable {w : ℕ} (d : Data L w I)

abbrev a (j : I) := (d.cut j).a
abbrev b (j : I) := (d.cut j).b

def hb (j : I) := Nat.log 2 (d.a j)
def cb (j : I) := w - d.hb j

abbrev h (j : I) := 2 ^ d.hb j
abbrev c (j : I) := 2 ^ d.cb j

def residue (x : Label L w I) : Box d.a :=
  fun j ↦ ((d.cut j).residue (x j).1, (d.cut j).residue (x j).2)

/-- Decode into Smith coordinates. -/
def frame (x : ComplexDigits w I) : Label L w I :=
  labelMap d.basis.val (toPrimePowerLabels L x)

def unframe (y : Label L w I) : ComplexDigits w I :=
  toBinaryLabels (labelMap d.basis⁻¹.val y)

/-- Physical label into hot-content residue. -/
def signal (x : ComplexDigits w I) : Box d.a :=
  d.residue (d.frame x)

/-- Signal routed into the physical generator labels. -/
def send (y : Box d.a) : ComplexDigits w I :=
  toBinaryLabels (resize (modulus L w) y)

def receive (z : ComplexDigits w I) : Box d.a :=
  resize d.a (toPrimePowerLabels L z)

/-- Split and convert to binary. -/
def parts (x : Label L w I) : Box d.c × Box d.h :=
  (resize d.c (resize d.b x), resize d.h (d.residue x))

/-- Ideal chart coordinates, before straightening. -/
def coords (x : ComplexDigits w I) : SubBus d.cb × SubBus d.hb :=
  d.parts (d.frame x)

def hotCoord (x : ComplexDigits w I) : SubBus d.hb :=
  resize d.h (d.signal x)

lemma hot_le' (j : I) : d.a j ≤ 2 * d.h j :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans (pow_succ' _ _).le

variable [Fact L.Prime]

lemma hot_le (j : I) : d.h j ≤ d.a j :=
  Nat.pow_log_le_self _ (NeZero.ne _)

lemma budget (j : I) : d.c j * d.h j = 2 ^ w := by
  have le : d.hb j ≤ w :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((d.hot_le j).trans
      ((Nat.le_of_dvd (NeZero.pos _) (d.cut j).dvd).trans (pow_depth_le _ _)))
  rw [c, h, ← pow_add, cb, Nat.sub_add_cancel le]

lemma cold_le (j : I) : d.c j ≤ 2*L * d.b j := by
  apply le_of_mul_le_mul_right _ (NeZero.pos (d.h j))
  rw [d.budget j]
  calc
    _ ≤ L ^ depth L w * L := (lt_pow_depth_mul L w).le
    _ = d.a j * d.b j * L := congrArg (· * L) (d.cut j).eq.symm
    _ ≤ (2 * d.h j) * d.b j * L := by gcongr; exact d.hot_le' j
    _ = _ := by ac_rfl

lemma card : Nat.card (ComplexDigits w I) = Nat.card (SubBus d.cb × SubBus d.hb) := by
  rw [Nat.card_prod, Nat.card_pi, Nat.card_pi, Nat.card_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Line, Nat.card_prod, Bits, Nat.card_zmod]
  rw [← d.budget j]
  ac_rfl

lemma approximateAction_gen (x : ComplexDigits w I) : approximateAction d.gen x = d.send (d.signal x) := by
  rw [OAI.LinearAlgebra.SmithCoordinates.gen, approximateAction_apply, labelMap_mul, send]
  congr 1
  ext j
  · rw [labelMap_fst, diagonal_transpose, mulVec_diagonal]
    exact (OAI.NumberTheory.ModulusFactorization.up_residue _ _).symm
  · rw [labelMap_snd, diagonal_transpose, mulVec_diagonal]
    exact (OAI.NumberTheory.ModulusFactorization.up_residue _ _).symm

lemma undo_inflate (y : Box d.a) : resize d.a (resize (modulus L w) y) = y := by
  ext <;> exact OAI.NumberTheory.ModulusFactorization.down_up _ _

def merge (z : Box d.b) (y : Box d.a) : Label L w I :=
  fun j ↦ ((d.cut j).combine (z j).1 (y j).1, (d.cut j).combine (z j).2 (y j).2)

lemma parts_merge (z : Box d.b) (y : Box d.a) :
    d.parts (d.merge z y) = (resize d.c z, resize d.h y) := by
  have hi : resize d.b (d.merge z y) = z := by
    ext <;> exact OAI.NumberTheory.ModulusFactorization.high_combine ..
  have lo : d.residue (d.merge z y) = y := by
    ext <;> exact OAI.NumberTheory.ModulusFactorization.residue_combine ..
  rw [parts, hi, lo]

def restore (p : SubBus d.cb × SubBus d.hb) : Label L w I :=
  d.merge (resize d.b p.1) (resize d.a p.2)

/-- Actual chart coordinates. -/
def chartEquiv : ComplexDigits w I ≃ (SubBus d.cb × SubBus d.hb) :=
  straighten d.card d.coords (fun p ↦ d.unframe (d.restore p))

def gauge : Gauge L w I :=
  ⟨d.gen, d.cb, d.hb, d.chartEquiv.symm⟩

lemma size_bounds :
    let s := 2 * Real.log (Nat.card (LinearMap.range d.gen.mulVecLin))
    width (SubBus d.hb) ≤ s ∧ s ≤ width (SubBus d.hb) + 2 * Real.log (2 ^ Fintype.card I) := by
  dsimp only
  rw [OAI.LinearAlgebra.SmithCoordinates.card_range]
  have hh : 0 < ∏ j, d.h j := Finset.prod_pos fun _ _ ↦ NeZero.pos _
  have le : ∏ j, d.h j ≤ ∏ j, d.a j := by gcongr; exact d.hot_le _
  have le' : ∏ j, d.a j ≤ (∏ j, d.h j) * 2 ^ Fintype.card I := by
    rw [mul_comm, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr; exact d.hot_le' _
  have eq : width (SubBus d.hb) = 2 * Real.log (↑(∏ j, d.h j)) := by
    rw [width, Nat.card_pi]
    simp only [Line, Bits, Nat.card_prod, Nat.card_zmod, Finset.prod_mul_distrib]
    rw [← sq, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have ph : (0:ℝ) < ↑(∏ j, d.h j) := Nat.cast_pos.mpr hh
  have pa : (0:ℝ) < ↑(∏ j, d.a j) := Nat.cast_pos.mpr (hh.trans_le le)
  rw [eq]
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log ph (Nat.cast_le.mpr le)) zero_le_two
  · rw [← mul_add, ← Real.log_mul ph.ne' (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log pa (by exact_mod_cast le')) zero_le_two

end
end Data

variable [Fact L.Prime] {w : ι → ℕ}

section
variable {s : Scale ι} (hw : CompatibleRadixScale s w) (d : ∀ i, Data L (w i) I)
include hw

lemma quasi_parts : s.QuasiAdditive (fun i ↦ (d i).parts) := by
  have hi := quasi_resize hw.null (fun i ↦ modulus L (w i)) (fun i ↦ (d i).b)
  have lo : s.QuasiAdditive (fun i ↦ (d i).residue) := by
    apply Scale.QuasiAdditive.of_additive
    intro i x y; ext <;> exact map_add (OAI.NumberTheory.ModulusFactorization.residue _) _ _
  exact ((quasi_resize hw.null (fun i ↦ (d i).b) (fun i ↦ (d i).c)).comp hi).pair
    ((quasi_resize hw.null (fun i ↦ (d i).a) (fun i ↦ (d i).h)).comp lo)

lemma near_parts_restore :
    s.Near (fun i p ↦ (d i).parts ((d i).restore p)) (fun _ p ↦ p) := by
  have hi := near_resize hw.null (fun i ↦ (d i).c) (fun i ↦ (d i).b) (2*L)
    (fun i ↦ (d i).cold_le)
  have lo := near_resize hw.null (fun i ↦ (d i).h) (fun i ↦ (d i).a) 1
    (fun i j ↦ ((d i).hot_le j).trans (one_mul _).ge)
  simp only [Data.restore, Data.parts_merge]
  exact (hi.comp_right (fun _ ↦ Prod.fst)).pair (lo.comp_right (fun _ ↦ Prod.snd))

lemma near_frame_unframe :
    s.Near (fun i y ↦ (d i).frame ((d i).unframe y)) (fun _ y ↦ y) := by
  refine ((quasi_labelMap (fun i ↦ (d i).basis.val)).map_near
    ((hw.near_toPrimePowerLabels_toBinaryLabels L I).comp_right (fun i y ↦ labelMap (d i).basis⁻¹.val y))).congr_right ?_
  intro i y
  rw [← labelMap_mul, Units.inv_mul, labelMap_one]

lemma quasi_coords : s.QuasiAdditive (fun i ↦ (d i).coords) :=
  (quasi_parts hw d).comp ((quasi_labelMap (fun i ↦ (d i).basis.val)).comp (hw.quasi_toPrimePowerLabels L I))

lemma near_chart : s.Near (fun i x ↦ (d i).chartEquiv x) (fun i ↦ (d i).coords) := by
  apply near_straighten (fun i ↦ (d i).card) (quasi_coords hw d)
  exact ((quasi_parts hw d).map_near
    ((near_frame_unframe hw d).comp_right (fun i ↦ (d i).restore))).trans
      (near_parts_restore hw d)

lemma qiso_chart : s.QuasiAdditiveEquiv (fun i ↦ (d i).chartEquiv) :=
  (near_chart hw d).symm.quasi (quasi_coords hw d)

lemma quasi_hotCoord : s.QuasiAdditive (fun i ↦ (d i).hotCoord) :=
  Scale.QuasiAdditive.snd.comp (quasi_coords hw d)

lemma quasi_send : s.QuasiAdditive (fun i ↦ (d i).send) :=
  (hw.quasi_toBinaryLabels L I).comp (quasi_resize hw.null (fun i ↦ (d i).a) (fun i ↦ modulus L (w i)))

lemma quasi_receive : s.QuasiAdditive (fun i ↦ (d i).receive) :=
  (quasi_resize hw.null (fun i ↦ modulus L (w i)) (fun i ↦ (d i).a)).comp (hw.quasi_toPrimePowerLabels L I)

lemma receive_approximateAction :
    s.Near (fun i x ↦ (d i).receive (approximateAction (d i).gen x)) (fun i ↦ (d i).signal) := by
  simp only [Data.approximateAction_gen]
  exact ((quasi_resize hw.null (fun i ↦ modulus L (w i)) (fun i ↦ (d i).a)).map_near
    ((hw.near_toPrimePowerLabels_toBinaryLabels L I).comp_right
      (fun i x ↦ resize (modulus L (w i)) ((d i).signal x)))).congr_right
        (fun i _ ↦ (d i).undo_inflate _)

lemma recover_signal :
    s.Near (fun i x ↦ resize (d i).a ((d i).hotCoord x)) (fun i ↦ (d i).signal) :=
  (near_resize hw.null (fun i ↦ (d i).a) (fun i ↦ (d i).h) 2
    (fun i ↦ (d i).hot_le')).comp_right (fun i ↦ (d i).signal)

end

section

variable [StateSpace.Facts] {B : ScaledFamily ι} {t : ℝ}

lemma back_le_of_factor (ht : 0 ≤ t) {X Y Z : ι → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
    {f : ∀ i, X i → Y i} {g : ∀ i, X i → Z i} {k : ∀ i, Y i → Z i}
    (hf : B.QuasiAdditive f) (hk : B.QuasiAdditive k) (fac : B.Near (fun i x ↦ k i (f i x)) g) :
    back g 0 (anchor B _ t) ≤ back f 0 (anchor B _ t) := by
  rw [← back_near (hk.comp hf) fac, back_comp hf hk]
  exact back_mono hf ((band_anchor B Z ht le_rfl).back hk).upper _

variable (hw : CompatibleRadixScale B.toScale w) (d : ∀ i, Data L (w i) I)
include hw

lemma hotCoord_reads (ht : 0 ≤ t) :
    back (fun i ↦ (d i).hotCoord) 0 (anchor B _ t) =
      matrixImage (fun i ↦ (d i).gen) 0 (anchor B _ t) := by
  apply le_antisymm
  · have hr := quasi_resize hw.null (fun i ↦ (d i).a) (fun i ↦ (d i).h)
    exact back_le_of_factor ht (hw.quasi_approximateAction (fun i ↦ (d i).gen))
      (hr.comp (quasi_receive hw d)) (hr.map_near (receive_approximateAction hw d))
  · have hr := quasi_resize hw.null (fun i ↦ (d i).h) (fun i ↦ (d i).a)
    exact back_le_of_factor ht (quasi_hotCoord hw d) ((quasi_send hw d).comp hr)
      (((quasi_send hw d).map_near (recover_signal hw d)).congr_right
        (fun i x ↦ ((d i).approximateAction_gen x).symm))

lemma reads (ht : 0 ≤ t) :
    Gauge.test B (fun i ↦ (d i).gauge) t =
      matrixImage (fun i ↦ (d i).gen) 0 (anchor B _ t) := by
  have he := qiso_chart hw d
  have hn : B.Near (fun i ↦ (d i).hotCoord) (fun i x ↦ ((d i).chartEquiv x).2) :=
    Scale.QuasiAdditive.snd.map_near (near_chart hw d).symm
  rw [← hotCoord_reads hw d ht, back_near (quasi_hotCoord hw d) hn,
    back_comp he.quasi .snd, back_eq_relabel he (le_back .snd _ _), back_snd _ (anchor_mono ht)]
  rfl

end

lemma solution (L : ℕ) [Fact L.Prime] (I : Type) [Fintype I] :
    ∃ g : ∀ w, Port L w I → Gauge L w I, Gauge.Good g := by
  classical
  let d (w) (P : Port L w I) : Data L w I := (OAI.LinearAlgebra.SmithCoordinates.exists_gen P).choose
  have gen (w) (P : Port L w I) : LinearMap.range (d w P).gen.mulVecLin = P :=
    (OAI.LinearAlgebra.SmithCoordinates.exists_gen P).choose_spec
  refine ⟨fun w P ↦ (d w P).gauge,
    ⟨gen, fun hw P ↦ (qiso_chart hw (fun i ↦ d _ (P i))).symm, ?_, ?_⟩⟩
  · intro ι s w hw P
    have bounds (i) := (d _ (P i)).size_bounds
    simp only [gen] at bounds
    let C : ℝ := 2 * Real.log (2 ^ Fintype.card I)
    apply le_antisymm
    · exact s.eval_mono (.of_forall fun i ↦ (bounds i).1)
    · rw [← add_zero (s.eval _), ← eval_const hw.null C, ← s.eval_add]
      exact s.eval_mono (.of_forall fun i ↦ (bounds i).2)
  · intro _ _ _ _ hw P _ ht
    exact reads hw (fun i ↦ d _ (P i)) ht

end SplitProof
end

public theorem hasSubmoduleCharts : HasSubmoduleCharts :=
  ⟨SplitProof.solution⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
