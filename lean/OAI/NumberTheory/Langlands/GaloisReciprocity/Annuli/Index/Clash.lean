module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index.LocalBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio.Pots

/-!
# Relative-index correction to a directed gap
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands Digit

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]

lemma fromReal (X Y : Plane p M) (h : boxOut p X Y ≠ ∞) :
    ENNReal.ofReal (boxGap p X Y / logP p) = gap X Y := by
  rw [boxGap, ENNReal.ofReal_div_of_pos (logP_pos p), ENNReal.ofReal_toReal h]
  rfl

lemma nonnegative (X Y : Plane p M) : 0 ≤ boxGap p X Y / logP p :=
  div_nonneg ENNReal.toReal_nonneg (logP_pos p).le

variable [Laws]
variable {X X' Y Y' G H : Plane p M}

lemma extend (a : G ≤ X) (b : G ≤ X') (h : gap X G = gap X' G) (l : H ≤ G) :
    gap X H = gap X' H := by
  rw [Laws.trans l a, Laws.trans l b, h]

lemma clash (a : G ≤ X) (a' : G ≤ X') (b : H ≤ Y) (b' : H ≤ Y')
    (h : gap X G = gap X' G) {J : ℝ≥0∞}
    (k : gap (X' ⊓ Y') (G ⊓ H) ≤ gap (X ⊓ Y) (G ⊓ H) + J)
    (fin : gap (X ⊓ Y) (G ⊓ H) ≠ ∞) :
    gap X Y ≤ gap X' Y' + J := by
  apply (ENNReal.add_le_add_iff_right fin).mp
  rw [←gap.cut (inf_le_of_left_le a) _ (inf_le_of_right_le b), extend a a' h inf_le_left,
    gap.cut (inf_le_of_left_le a') _ (inf_le_of_right_le b'), add_assoc]
  exact add_le_add le_rfl (k.trans_eq (add_comm ..))

lemma same (a : G ≤ X) (a' : G ≤ X') (h : gap X G = gap X' G)
    (b : X ≤ Y) (b' : X' ≤ Y) (fin : gap X G ≠ ∞) :
    gap Y X = gap Y X' := by
  apply (ENNReal.add_left_inj fin).mp
  rw [←Laws.trans a b, h, ←Laws.trans a' b']

variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D] [API]
variable {R S R' S' U V : DRaw p D}

omit [Laws] in
lemma lt_top (a : IsLat R) (b : IsLat S) : gap R S ≠ ∞ := by
  rw [←fromReal R S (FiberFacts.finite a b)]
  exact ENNReal.ofReal_ne_top

lemma corrected (r : IsLat R) (s : IsLat S) (r' : IsLat R') (s' : IsLat S')
    (u : IsLat U) (v : IsLat V)
    (ru : U ≤ R) (ru' : U ≤ R') (sv : V ≤ S) (sv' : V ≤ S')
    (h : gap R U = gap R' U)
    {J : ℝ} (hj : 0 ≤ J)
    (k : gap (R' ⊓ S') (U ⊓ V) ≤ gap (R ⊓ S) (U ⊓ V) + ENNReal.ofReal J) :
    boxGap p R S ≤ boxGap p R' S' + J * logP p := by
  have g := clash ru ru' sv sv' h k (lt_top (r.inf s) (u.inf v))
  rw [←fromReal R S (FiberFacts.finite r s), ←fromReal R' S' (FiberFacts.finite r' s'),
    ←ENNReal.ofReal_add (nonnegative ..) hj,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (nonnegative ..) hj),
    div_le_iff₀ (logP_pos p), add_mul, div_mul_cancel₀ _ (logP_pos p).ne'] at g
  exact g

lemma same_cost (r : IsLat R) (r' : IsLat R') (u : IsLat U)
    (ru : U ≤ R) (ru' : U ≤ R') (b : R ≤ std p _) (b' : R' ≤ std p _)
    (h : gap R U = gap R' U) :
    boxGap p (std p _) R = boxGap p (std p _) R' := by
  have a := same ru ru' h b b' (lt_top r u)
  rw [←fromReal _ _ (FiberFacts.finite (isLat_std ..) r),
    ←fromReal _ _ (FiberFacts.finite (isLat_std ..) r'),
    ENNReal.ofReal_eq_ofReal_iff (nonnegative ..) (nonnegative ..),
    div_left_inj' (logP_pos p).ne'] at a
  exact a

open Studio Pricing

variable {n : ℕ} {I : Type} [Fintype I] {c : I → Shade} {t : Taper}
variable {s r : ℝ} {Ω Ψ : Vessel p n I}

def inner (p n : ℕ) [Fact p.Prime] (I : Type) (t : Taper) (s : ℝ) : Vessel p n I :=
  pot p n t (fun _ => 2) s

/-- Preservation at one endpoint. -/
structure Spin (t : Taper) (c : I → Shade) (s : ℝ) (Ω : Vessel p n I) : Prop where
  pos : 0 ≤ s
  cage : Cage t s Ω
  len : gap Ω (inner p n I t s) = gap (pot p n t c s) (inner p n I t s)

def joint (t : Taper) (s r : ℝ) (q : ℚ) (Ω Ψ : Vessel p n I) :=
  gap (qshift q Ω ⊓ Ψ) (qshift q (inner p n I t s) ⊓ inner p n I t r)

lemma Spin.cost (h : Spin t c s Ω) :
    boxGap p (std p _) Ω = boxGap p (std p _) (pot p n t c s) := by
  have b {U : Vessel p n I} (a : Cage t s U) : U ≤ std p _ := by
    simpa [shift_zero] using (a.bounds h.pos).2
  exact same_cost h.cage.lat pot_lat pot_lat h.cage.hot (pot_cage h.pos).hot (b h.cage)
    (b (pot_cage h.pos)) h.len

lemma Spin.swap (h : Spin t c s Ω) (k : Spin t c r Ψ)
    {J : ℝ} (hj : 0 ≤ J)
    (e : ∀ q : ℚ, 0 < q →
      joint t s r q (pot p n t c s) (pot p n t c r) ≤ joint t s r q Ω Ψ + ENNReal.ofReal J) :
    Swap t c s r Ω Ψ J := by
  intro q hq
  refine corrected (h.cage.lat.qshift _) k.cage.lat (pot_lat.qshift _) pot_lat
    (pot_lat.qshift _) pot_lat (qshift_mono h.cage.hot)
    (qshift_mono (pot_cage h.pos).hot) k.cage.hot (pot_cage k.pos).hot ?_ hj (e q hq)
  simp only [qshift, gap.injective (qmul_bijective _ _ _).1]
  exact h.len

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index
