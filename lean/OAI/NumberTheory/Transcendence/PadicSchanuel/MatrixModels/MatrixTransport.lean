module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixPermutations
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Adjunction

/-!
# Transport of states along modular matrices

The approximate label action induces image and preimage operations on limit states. The
image is the least target subject to a prescribed lower bound, and the preimage is the
greatest source subject to a prescribed upper bound.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth

open LimitState
open scoped Alphabet

variable {ι : Type} {b : ι → ℕ} {L : ℕ} {I J H : Type}
variable [Fintype I] [Fintype J] [Fintype H]
variable {B : ScaledFamily ι} [StateSpace.Facts]

def MapsByApproximateAction (M : ∀ i, Matrix J I (R L (b i))) (x : Register B b I) (y : Register B b J) : Prop :=
  LimitState.Map (fun i ↦ approximateAction (M i)) y x

/-- Wire push. -/
abbrev matrixImage (M : ∀ i, Matrix J I (R L (b i))) (l : ℝ) (x : Register B b I) : Register B b J :=
  back (fun i ↦ approximateAction (M i)) l x

/-- Wire pull. -/
abbrev matrixPreimage (M : ∀ i, Matrix J I (R L (b i))) (u : ℝ) (y : Register B b J) : Register B b I :=
  forward (fun i ↦ approximateAction (M i)) u y

variable {x x' : Register B b I} {y y' : Register B b J} {z : Register B b H}
variable {M M' : ∀ i, Matrix J I (R L (b i))} {N : ∀ i, Matrix H J (R L (b i))}
variable {l u t : ℝ}

namespace MapsByApproximateAction

lemma map (h : MapsByApproximateAction M x y) : LimitState.Map (fun i ↦ approximateAction (M i)) y x := h

lemma weaken (h : MapsByApproximateAction M x y) (hx : x' ≤ x) (hy : y ≤ y') : MapsByApproximateAction M x' y' :=
  h.map.weaken hy hx

lemma inf (h : MapsByApproximateAction M x y) (h' : MapsByApproximateAction M x' y') : MapsByApproximateAction M (x ⊓ x') (y ⊓ y') :=
  h.map.inf h'.map

lemma sup (h : MapsByApproximateAction M x y) (h' : MapsByApproximateAction M x' y') : MapsByApproximateAction M (x ⊔ x') (y ⊔ y') :=
  h.map.sup h'.map

lemma congr (h : MapsByApproximateAction M x y) (hM : ∀ᶠ i in B.U, M i = M' i) : MapsByApproximateAction M' x y :=
  h.map.congr_eventually (hM.mono fun _ hi _ ↦ by rw [hi])

lemma matrixImage_le (h : MapsByApproximateAction M x y) (hy : anchor B _ l ≤ y) :
    matrixImage M l x ≤ y :=
  h.map.back_le hy

lemma le_matrixPreimage (h : MapsByApproximateAction M x y) (hx : x ≤ anchor B _ u) :
    x ≤ matrixPreimage M u y :=
  h.map.le_forward hx

variable (L) in
lemma zero (x : Register B b I) (y : Register B b J) :
    MapsByApproximateAction (L := L) (fun _ ↦ 0) x y :=
  map_thin (Scale.Thin.zero.congr fun _ _ ↦ (approximateAction_zero _).symm) _ _

end MapsByApproximateAction

variable [Fact L.Prime]

section

variable (w : CompatibleRadixScale B.toScale b)
include w

lemma MapsByApproximateAction.add (h : MapsByApproximateAction M x y) (h' : MapsByApproximateAction M' x y) :
    MapsByApproximateAction (fun i ↦ M i + M' i) x y :=
  (h.map.add h'.map).of_near (w.approximateAction_add _ _).symm

lemma MapsByApproximateAction.neg (h : MapsByApproximateAction M x y) :
    MapsByApproximateAction (fun i ↦ -M i) x y :=
  h.map.neg.of_near (w.approximateAction_neg _).symm

lemma MapsByApproximateAction.mul (h : MapsByApproximateAction N y z) (h' : MapsByApproximateAction M x y) :
    MapsByApproximateAction (fun i ↦ N i * M i) x z :=
  (h'.map.comp h.map).of_near (w.approximateAction_mul _ _).symm

namespace CompatibleRadixScale

variable (L) in
lemma maps_approximateAction_one [DecidableEq I] :
    MapsByApproximateAction (L := L) (fun _ ↦ 1) x x' ↔ x ≤ x' :=
  (map_near (w.approximateAction_one L I)).trans map_id_iff

variable (M) in
lemma maps_approximateAction_of_bounds (hx : x ≤ anchor B _ t) (hy : anchor B _ t ≤ y) :
    MapsByApproximateAction M x y :=
  map_of_bounds (w.quasi_approximateAction M) hy hx

lemma matrixImage_le (hy : anchor B _ l ≤ y) :
    matrixImage M l x ≤ y ↔ MapsByApproximateAction M x y :=
  back_le_iff (w.quasi_approximateAction _) hy

lemma le_matrixPreimage (hx : x ≤ anchor B _ u) :
    x ≤ matrixPreimage M u y ↔ MapsByApproximateAction M x y :=
  le_forward_iff (w.quasi_approximateAction _) hx

lemma band_matrixImage (M : ∀ i, Matrix J I (R L (b i))) (hx : x.Band l u) :
    (matrixImage M l x).Band l u :=
  hx.back (w.quasi_approximateAction M)

lemma band_matrixPreimage (M : ∀ i, Matrix J I (R L (b i))) (hy : y.Band l u) :
    (matrixPreimage M u y).Band l u :=
  hy.forward (w.quasi_approximateAction M)

lemma maps_approximateAction_matrixImage (M : ∀ i, Matrix J I (R L (b i))) (l : ℝ) (x : Register B b I) :
    MapsByApproximateAction M x (matrixImage M l x) :=
  map_back (w.quasi_approximateAction M) l x

lemma maps_approximateAction_matrixPreimage (M : ∀ i, Matrix J I (R L (b i))) (u : ℝ) (y : Register B b J) :
    MapsByApproximateAction M (matrixPreimage M u y) y :=
  map_forward (w.quasi_approximateAction M) u y

lemma matrixImage_mul (N : ∀ i, Matrix H J (R L (b i))) (M : ∀ i, Matrix J I (R L (b i)))
    (l : ℝ) (x : Register B b I) :
    matrixImage (fun i ↦ N i * M i) l x = matrixImage N l (matrixImage M l x) :=
  (back_near (w.quasi_approximateAction _) (w.approximateAction_mul N M) _ _).trans
    (back_comp (w.quasi_approximateAction N) (w.quasi_approximateAction M) _ _)

lemma matrixPreimage_mul (N : ∀ i, Matrix H J (R L (b i))) (M : ∀ i, Matrix J I (R L (b i)))
    (u : ℝ) (z : Register B b H) :
    matrixPreimage (fun i ↦ N i * M i) u z = matrixPreimage M u (matrixPreimage N u z) :=
  (forward_near (w.quasi_approximateAction _) (w.approximateAction_mul N M) _ _).trans
    (forward_comp (w.quasi_approximateAction N) (w.quasi_approximateAction M) _ _)

variable (L) in
lemma matrixImage_one [DecidableEq I] (hx : anchor B _ l ≤ x) :
    matrixImage (L := L) (fun _ ↦ 1) l x = x :=
  (back_near (w.quasi_approximateAction _) (w.approximateAction_one L I) _ _).trans
    ((back_id _ _).trans (sup_eq_left.mpr hx))

variable (L) in
lemma matrixPreimage_one [DecidableEq I] (hx : x ≤ anchor B _ u) :
    matrixPreimage (L := L) (fun _ ↦ 1) u x = x :=
  (forward_near (w.quasi_approximateAction _) (w.approximateAction_one L I) _ _).trans
    ((forward_id _ _).trans (inf_eq_left.mpr hx))

lemma matrixImage_congr (h : ∀ᶠ i in B.U, M i = M' i) (l : ℝ) (x : Register B b I) :
    matrixImage M l x = matrixImage M' l x :=
  back_near (w.quasi_approximateAction M) (.of_eventually (h.mono fun _ hi _ ↦ by rw [hi])) _ _

lemma matrixPreimage_congr (h : ∀ᶠ i in B.U, M i = M' i) (u : ℝ) (y : Register B b J) :
    matrixPreimage M u y = matrixPreimage M' u y :=
  forward_near (w.quasi_approximateAction M) (.of_eventually (h.mono fun _ hi _ ↦ by rw [hi])) _ _

end CompatibleRadixScale
end

/-! ## Physical fly -/

namespace CompatibleRadixScale

variable [HasMatrixPermutationModels] [DecidableEq I] (w : CompatibleRadixScale B.toScale b)
include w

omit [StateSpace.Facts] in
lemma qiso_fly (g : ∀ i, GL I (R L (b i))) :
    B.QuasiAdditiveEquiv (fun i ↦ fly (g i)) :=
  w.quasi_fly g

lemma relabel_fly_le (g : ∀ i, GL I (R L (b i))) :
    relabel (fun i ↦ fly (g i)) x ≤ x' ↔ MapsByApproximateAction (fun i ↦ (g i).val) x x' :=
  (relabel_le (w.qiso_fly g)).trans (map_near (w.near_fly_symm g))

lemma le_relabel_fly (g : ∀ i, GL I (R L (b i))) :
    x' ≤ relabel (fun i ↦ fly (g i)) x ↔ MapsByApproximateAction (fun i ↦ (g i)⁻¹.val) x' x :=
  (le_relabel (w.qiso_fly g)).trans (map_near (w.near_fly g))

lemma relabel_fly_eq (g : ∀ i, GL I (R L (b i))) :
    relabel (fun i ↦ fly (g i)) x = x' ↔
      MapsByApproximateAction (fun i ↦ (g i).val) x x' ∧ MapsByApproximateAction (fun i ↦ (g i)⁻¹.val) x' x := by
  rw [le_antisymm_iff, w.relabel_fly_le, w.le_relabel_fly]

lemma relabel_fly_eq_of_length (g : ∀ i, GL I (R L (b i)))
    (h : MapsByApproximateAction (fun i ↦ (g i).val) x x') (h' : x'.length ≤ x.length) :
    relabel (fun i ↦ fly (g i)) x = x' :=
  LimitState.eq_of_length_le ((w.relabel_fly_le g).mpr h)
    ((length_relabel (w.qiso_fly g) x).symm ▸ h')

lemma relabel_fly_eq_matrixImage (g : ∀ i, GL I (R L (b i))) (hx : anchor B _ l ≤ x) :
    relabel (fun i ↦ fly (g i)) x = matrixImage (fun i ↦ (g i).val) l x :=
  ((back_near (w.quasi_approximateAction _) (w.near_fly_symm g).symm _ _).trans
    (back_eq_relabel (w.qiso_fly g).symm hx)).symm

lemma relabel_fly_eq_matrixPreimage (g : ∀ i, GL I (R L (b i))) (hx : x ≤ anchor B _ u) :
    relabel (fun i ↦ fly (g i)) x = matrixPreimage (fun i ↦ (g i)⁻¹.val) u x :=
  ((forward_near (w.quasi_approximateAction _) (w.near_fly g).symm _ _).trans
    (forward_eq_relabel (w.qiso_fly g) hx)).symm

end CompatibleRadixScale

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
