module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Split
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Node.Price
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc.Look
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Mill.Shift

/-!
# Clearing spanning matrices around a node
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle

open Tube Node Pricing
open Costume Matrix Play Index PlusSt PlusSt
open scoped Matrix.Norms.Elementwise
open Spindle Paint Disc

variable {p : ℕ} [Fact p.Prime] [Theory]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

namespace Mill

variable [Theta][Divisors][WittData](M : Mill p I k)
variable {d : Deck}

lemma clearing (h : Inside p d) (j : Stroke p) (hj : Fleck j) {a : ℕ} {C : ℝ}
    (w : Window p (Pad p a) d k C)
    (hx : w.X = wall p d) (hy : w.Y = brush j (wall p d)) :
    ∃ A, w.Certified A ∧
      (∀ e (l : e ≤ d), Calm p e → w.Clears A l (M.reel.spin e j)) ∧
      A * M.spokes d 1 = w.X ^ k • M.spokes d j := by
  obtain ⟨u, r⟩ := (spoke_wall h).pow_pow (n := k)
  have x : u.val * spoke p d ^ k = w.X ^ k := by rwa [hx, mul_comm]
  have y : brush j u.val * brush j (spoke p d) ^ k = w.Y ^ k := by
    rw [hy, ← _root_.map_pow, ← _root_.map_mul, x, hx, _root_.map_pow]
  let A := u.val • (M.spokes d j * M.rims d 1)
  let B := brush j u.val • (M.spokes d 1 * M.rims d j)
  have f : A * M.spokes d 1 = w.X ^ k • M.spokes d j := by
    unfold A
    rw [smul_mul_assoc, _root_.mul_assoc, inner, brush_one, mul_smul_comm,
      _root_.mul_one, smul_smul, x]
  have g : B * M.spokes d j = w.Y ^ k • M.spokes d 1 := by
    unfold B
    rw [smul_mul_assoc, _root_.mul_assoc, inner, mul_smul_comm,
      _root_.mul_one, smul_smul, y]
  refine ⟨A, ⟨B, ?_, ?_⟩, ?_, f⟩
  · unfold B
    rw [mul_smul_comm, ← _root_.mul_assoc, f, smul_mul_assoc, outer, smul_comm _ (w.X ^ k),
      smul_smul (brush j _), y, smul_smul]
  · unfold A
    rw [mul_smul_comm, ← _root_.mul_assoc, g, smul_mul_assoc, outer, brush_one,
      smul_comm _ (w.Y ^ k), smul_smul u.val, x, smul_smul, mul_comm (w.Y ^ k)]
  · intro e l calm
    apply (M.unit_spokes calm 1).mul_left_inj.mp
    rw [smul_mul_assoc, M.spin_inv_spokes calm, ← M.restrict (one_mem_germ (fleck p)) l,
      ← Matrix.map_mul, f, send_scale, M.restrict hj]

namespace Split

variable {M} {a : ℕ} {sharp : Bool} {c : I → Shade} (s : M.Split a sharp c) {j : Stroke p}

omit [WittData] in
lemma shape (ha : 0 < a) (h : (1 : ℝ) ∈ d) (f : Fleck j) (l : Live a j) (b : cross (stir a j) s.ref = s.ref)
    {A : Matrix I I (Bath p d)} (e : A * M.spokes d 1 = wall p d ^ k • M.spokes d j) :
    A.map (lens p a h) * s.basis.val =
    (s.basis.val.map (stir a j)) * diagonal (fun i =>
       bead p a ^ (k - s.weight i) * stir a j (bead p a) ^ s.weight i) := by
  let D := diagonal (fun i => bead p a ^ s.weight i)
  have fixed : s.ref.val.map (stir a j) = s.ref.val := congrArg Units.val b
  have id : (A.map (lens p a h) * s.basis.val) * D =
      bead p a ^ k • ((s.basis.val * D).map (stir a j)) := by
    unfold D
    rw [_root_.mul_assoc, ← s.split, ← _root_.mul_assoc, M.at_node ha h f l e,
      _root_.map_pow, lens_wall, smul_mul_assoc, Matrix.map_mul, fixed]; rfl
  refine Matrix.ext fun i t => ?_
  have r := congrArg (fun z => z i t) id
  simp only [D, mul_diagonal, Matrix.smul_apply, smul_eq_mul, map_apply,
    _root_.map_mul, _root_.map_pow] at r
  rw [mul_diagonal, map_apply]
  apply ((bead_regular p a).pow (s.weight t)).right
  dsimp only
  rw [r, show bead p a ^ k = bead p a ^ (k - s.weight t) * bead p a ^ s.weight t by
    rw [← pow_add, Nat.sub_add_cancel (s.small t)]]
  ring

omit [Theory][Theta][Divisors][WittData] in
private lemma image {R : Type}[NormedCommRing R][Algebra (AinfC p) R]
    {A : Matrix I I R} {B C : Change I R} {z : I → R}
    (h : A * B.val = C.val * diagonal z) :
    (Index.wheel p A).range = roll C (Case p z) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change A *ᵥ x ∈ _
    obtain ⟨y, rfl⟩ := (action B).surjective x
    change A *ᵥ (B.val *ᵥ y) ∈ _
    rw [mulVec_mulVec, h, ← mulVec_mulVec]
    apply roll_mem
    rw [mem_case]
    intro i
    rw [mulVec_diagonal]
    exact dvd_mul_right _ _
  · apply roll_le.mpr
    intro x hx
    rw [mem_case] at hx
    choose y e using hx
    refine ⟨B.val *ᵥ y, ?_⟩
    change A *ᵥ _ = _
    rw [mulVec_mulVec, h, ← mulVec_mulVec]
    congr 1
    ext i
    rw [mulVec_diagonal, e]

lemma site (ha : 0 < a) (h : (1 : ℝ) ∈ d) (f : Fleck j) (l : Live a j) (b : cross (stir a j) s.ref = s.ref)
    {C : ℝ} (w : Window p (Pad p a) d k C)
    (hx : w.X = wall p d) (hy : w.Y = brush j (wall p d)) (rd : w.read = reader p a h)
    {A : Matrix I I (Bath p d)} (e : A * M.spokes d 1 = w.X ^ k • M.spokes d j) :
    w.site A = roll (cross (stir a j) s.basis)
      (Case p (fun i => w.pair.punch k (s.weight i))) := by
  have bx : w.read w.X = bead p a := by rw [rd, hx]; exact lens_wall ..
  have by' : w.read w.Y = stir a j (bead p a) := by
    rw [← bx, hx, hy, rd]
    exact (l.lens h _).symm
  have x := bx ▸ w.left
  have y := by' ▸ w.right
  rw [hx] at e
  rw [Window.site, rd]
  change (Index.wheel p (A.map (lens p a h))).range = _
  refine (image (C := cross (stir a j) s.basis) (s.shape ha h f l b e)).trans ?_
  congr 1
  exact case_assoc fun _ => x.pow_pow.mul_mul y.pow_pow

section
omit [Theta][Divisors][WittData]
lemma flag_cost : ∃ B, 0 ≤ B ∧ Flagged c p B s.U := by
  let r := max 1 (max ‖s.U.val‖ ‖s.U⁻¹.val‖)
  let B := Real.log r / Real.log p
  have v : 1 ≤ r := le_max_left ..
  have e : pRad p (-B) = r := pRad_log _ (zero_lt_one.trans_le v)
  refine ⟨B, div_nonneg (Real.log_nonneg v) (Real.log_nonneg (one_lt_p p).le),
    s.upper, s.lower, ?_, ?_⟩
  · rw [e]; exact le_max_of_le_right (le_max_left ..)
  · rw [e]; exact le_max_of_le_right (le_max_right ..)

omit [DecidableEq I] in
private lemma bound (l : Live a j) (Z : Matrix I I (Pad p a)) :
    ‖Z.map (stir a j)‖ ≤ ‖Z‖ :=
  (Matrix.norm_le_iff (norm_nonneg _)).mpr fun _ _ => (l.2 _).trans (norm_entry ..)

private lemma band {W : Type} {z : I → W} {Z : Change I (Pad p a)} (h : Block z Z) :
    Block z (cross (stir a j) Z) := by
  constructor <;> intro i r ne
  · rw [cross_val, map_apply, h.front _ _ ne, _root_.map_zero]
  · rw [cross_inv_val, map_apply, h.rear _ _ ne, _root_.map_zero]

end

variable {T : Tariff}

omit [Theta] [Divisors] in
lemma pattern {M : Mill p I T.k} (s : M.Split a T.sharp c)
    {B} {q : Pair p (Pad p a)} (cost : Flagged c p B s.U) (l : Live a j) :
    Pattern q T c B
      (roll (cross (stir a j) s.basis) (Case p (fun i => q.punch T.k (s.weight i)))) := by
  refine ⟨cross (stir a j) s.U, cross (stir a j) s.V, s.weight, s.palette, ?_, ?_, s.small,
    band s.block, s.phase, ?_⟩
  · refine ⟨?_, ?_, (bound l _).trans cost.front, (bound l _).trans cost.rear⟩
    · intro i r ne
      rw [cross_val, map_apply, cost.upper _ _ ne, _root_.map_zero]
    · intro i r ne
      rw [cross_inv_val, map_apply, cost.lower _ _ ne, _root_.map_zero]
  · exact ⟨(bound l _).trans s.safe.front, (bound l _).trans s.safe.rear⟩
  · rw [s.factor, cross_mul, cross_mul, roll_mul, roll_mul]
    congr 2
    exact roll_cases (band (j := j) s.grade) (q.punch T.k)

theorem spun [Laws][TLaws]{M : Mill p I T.k} (s : M.Split a T.sharp c)
    (ha : 0 < a) {B} (cost : Flagged c p B s.U) :
    ∀ᶠ j in germ p, Spun (Pad p a) M.reel c T (packing a T.k) B (a + 2) j := by
  filter_upwards [windows p a T.k, fleck p, live p a, s.fixed] with j t f l b d g h y co
  obtain ⟨w, x, v, r, n⟩ := t d h (to_grand g) y co
  obtain ⟨A, u, c', e⟩ := M.clearing g j f w x v
  refine ⟨w, A, u, ?_, c', n⟩
  rw [s.site ha h f l b w x v r e]
  exact s.pattern cost l

end Split

end Mill

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle
