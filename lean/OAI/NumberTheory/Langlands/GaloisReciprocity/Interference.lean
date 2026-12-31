module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ignite
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.StackBill
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Fresh interference

Bill for a hot read on `(A,X,Z)` with extra additive interference
`c X` in the read of `Z + r Y`. We compare that bill to the *joint*
bill for reading it along with `X + s Y`.

* The joint bill is at most the sum of the two bills, by concavity.
* The interfering bill is at most the joint bill plus the static shear
  fee: using the complementary cold direction varying the first read,
  we see only fresh registers. (Its orbits vary `X` by `a` and `Z` by
  `-c a` keeping everything else fixed.)
* Removing the interference and changing `r` to `r - c s` leaves
  the joint bill unchanged.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open EN Fwd Physics

variable {S : Static} {A B D E : Alphabet} {C : Climate S}

namespace Climate.Valid

variable (h : C.Valid) (X : Screen S)

include h in
theorem bell_lr (p : Port (A.prod B) D) (t : ℝ) :
    C.bell X p t = C.bell X ((Port.left _ _).trans p) t +
      C.bell X ((Port.right _ _).trans p) t := by
  have := h.bell_joint X (Port.apart A B) t
  change C.bell X (.refl _) _ = _ at this
  rw [bell_trans, bell_trans, ← Rack.run_add, ← this, ← bell_trans, Port.refl_trans]


include h in
theorem bell_r (p : Port (A.prod B) D) (t : ℝ) :
    C.bell X ((Port.right _ _).trans p) t = C.bell X p t +
      C.bell X ((Port.left _ _).trans p) (-t) := by
  have e := h.tag_cancel_joint (Port.apart A B).symm t
  change _ = C.tag (Lab.Gate.swap B A).port _ + _ at e
  conv_rhs at e =>
    lhs
    rw [Climate.tag, h.run_thermal_gate, ← tag_refl]
  rw [bell_trans]
  unfold bell
  rw [e, Screen.play_add, Rack.run_add, ← Screen.play_run, ← tag_trans, Port.refl_trans,
    ← Screen.play_run, ← tag_trans]

end Climate.Valid

namespace Interference

variable {W : Type} [Finite W] [CommRing W] {υ : Type} [Fintype υ]
variable (p : Port (GroupLab W υ) A)

abbrev aux (W : Type) [Finite W] [CommRing W] := (WordLab W).prod (WordLab W)

def duo (s d : υ → W) : Port (aux W) (A.prod (aux W)) :=
  onRow (Z := WordLab (W × W)) p (fun y ↦ (s ⬝ᵥ y, d ⬝ᵥ y))

theorem orbit_duo (s d : υ → W) (x y : A.prod (aux W)) :
    (duo p s d).Orbit x y ↔ x.1 = y.1 := by
  unfold Port.Orbit duo
  constructor
  · intro h
    rw [← h]; rfl
  · intro h
    dsimp [onRow]
    rw [h, add_sub_cancel_right]
    rfl


abbrev mix (c : W) : (aux W).Gate (aux W) :=
  shear (.ofFinite W) ⟨(c * ·), trivial⟩

abbrev coupler (s d : υ → W) (c : W) :=
  (mix c).symm.port.trans (duo p s d)

def ear (r : υ → W) (c : W) : Port (WordLab W) (A.prod (aux W)) :=
  (Port.right _ _).trans (coupler p 0 r c)

theorem getR (s d : υ → W) (c : W) (a : A.prod (aux W)) :
    ((Port.right _ _).trans (coupler p s d c)).get a =
      a.2.2 + (d + c • s) ⬝ᵥ p.get a.1 + c * a.2.1 := by
  change a.2.2 + d ⬝ᵥ p.get a.1 + c * (a.2.1 + s ⬝ᵥ p.get a.1) = _
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

theorem get_ear (r : υ → W) (c : W) (a : A.prod (aux W)) :
    (ear p r c).get a = a.2.2 + r ⬝ᵥ p.get a.1 + c * a.2.1 := by
  rw [ear, getR, smul_zero, add_zero]

theorem orbitL (s d : υ → W) (c : W) (a b : A.prod (aux W)) :
    ((Port.left _ _).trans (coupler p s d c)).Orbit a b ↔
      (((Port.left _ _).trans (mix c).symm.port).trans (.right _ _)).Orbit a b := by
  simp only [coupler, Port.orbit_trans, orbit_duo, Port.orbit_port, and_true,
    true_and, Port.orbit_left, Port.orbit_right]

  apply and_congr_right
  intro h
  change ((Port.right _ _).trans (coupler p s d c)).get a =
    ((Port.right _ _).trans (coupler p s d c)).get b ↔
      a.2.2 + c * a.2.1 = b.2.2 + c * b.2.1
  rw [getR, getR, h, add_right_comm a.2.2, add_right_comm b.2.2, add_left_inj]

variable (C) (X : Screen S) (y : X.Flag A) (x z : State C.G (WordLab W))

def scene := X.adjoin y (gas W C (x ⊗ₑ z))

def bill (r : υ → W) (c : W) : ℝ :=
  -pairing (scene C X y x z) (C.bell X (ear p r c) (temp W)) + X.rank * plain W C .low z

def joint (s d : υ → W) : ℝ :=
  -pairing (scene C X y x z) (C.bell X (duo p s d) (temp W)) + X.rank * plain W C .low x +
    X.rank * plain W C .low z



variable {C} (h : C.Valid)
include h

theorem bill_zero (r : υ → W) :
    bill C p X y x z r 0 = price C p .low X y z r := by
  have hot : C.bell X (ear p r 0) (temp W) =
      C.bell X ((wire p .low r).trans (plug A (.right _ _))) (temp W) := by
    apply h.bell_hot X (temp_nonneg _)
    intro a b
    rw [get_ear, get_ear, zero_mul, zero_mul, add_zero, add_zero]
    rfl
  have sp : SplitOff (.right _ _) z (x ⊗ₑ z) := by
    exact ⟨_, x, Lab.Gate.swap _ _, rfl, push_swap ..⟩
  rw [bill, scene, hot, Climate.bell_trans, h.pairing_split X W y sp, price, ← Score2.pairing_eq]
  rfl

theorem sandwich (s d : υ → W) (c : W) :
    joint C p X y x z s d ≤ price C p .low X y x s + bill C p X y x z (d+c • s) c ∧
    bill C p X y x z (d+c • s) c ≤ joint C p X y x z s d + X.rank * shearFee C c x z := by
  let q := coupler p s d c
  have duoEq : C.bell X (duo p s d) (temp W) = C.bell X q (temp W) := by
    apply h.bell_hot X (temp_nonneg _)
    intro a b
    exact (mix c).injective.eq_iff.symm
  have earEq : C.bell X (ear p (d+c • s) c) (temp W) =
      C.bell X ((Port.right _ _).trans q) (temp W) := by
    apply h.bell_hot X (temp_nonneg _)
    intro a b
    unfold q
    rw [get_ear, get_ear, getR, getR]
  let L := (Port.left _ _).trans q
  let R := (Port.right _ _).trans q
  rw [joint, duoEq, bill, earEq]
  constructor
  · have e :
        price C p .low X y x s =
        -pairing (scene C X y x z) (C.bell X L (temp W)) + X.rank * plain W C .low x := by
      have hot : C.bell X L (temp W) =
          C.bell X ((wire p .low s).trans (plug A (.left _ _))) (temp W) :=
        h.bell_hot X (temp_nonneg _) fun _ _ ↦ Iff.rfl
      have sp : SplitOff (.left _ _) x (x ⊗ₑ z) :=
        ⟨_, z, .refl _, Port.trans_refl _, push_refl _⟩
      rw [price, ← Score2.pairing_eq, scene, hot, Climate.bell_trans, h.pairing_split X W y sp]
      rfl
    rw [e, h.bell_lr X q]
    linarith only [X.pairing_add_right_ge (scene C X y x z) (C.bell X L (temp W)) (C.bell X R (temp W))]
  · have e :
        X.rank * (-plain W C .low x - shearFee C c x z) ≤
          pairing (scene C X y x z) (C.bell X L (-temp W)) := by
      rw [h.bell_cold X (neg_nonpos.mpr (temp_nonneg _)) (orbitL p s d c), scene, h.pairing_right]
      exact mul_le_mul_of_nonneg_left (h.read_fee_complement W (mix c) _ _) X.rank_nonneg
    rw [h.bell_r X q]
    linarith only [e, X.pairing_add_right_ge (scene C X y x z) (C.bell X q (temp W))
      (C.bell X L (-temp W))]

theorem bill_le (r : υ → W) (c : W) :
    bill C p X y x z r c ≤ price C p .low X y z r + X.rank * shearFee C c x z := by
  have a := (sandwich p X y x z h 0 r c).2
  have b := (sandwich p X y x z h 0 r 0).1
  rw [smul_zero, add_zero] at a b
  rw [bill_zero p X y x z h, h.price_zero, zero_add] at b
  exact a.trans (add_le_add b le_rfl)

theorem price_combine (c : W) (r s : υ → W) :
    price C p .low X y z (r - c • s) ≤
      price C p .low X y z r + price C p .low X y x s + X.rank * shearFee C c x z := by
  have free : shearFee C 0 x z = 0 := by
    have e : mix (0 : W) = .refl _ := by
      ext a
      exact Prod.ext rfl (show a.2 + (0 : W) * a.1 = a.2 by simp)
    change _ * fee (mix 0) x z = 0
    rw [e, fee_refl, mul_zero]
  have a := (sandwich p X y x z h s (r-c • s) 0).2
  have b := (sandwich p X y x z h s (r-c • s) c).1
  rw [free, zero_smul, add_zero, bill_zero p X y x z h] at a
  rw [sub_add_cancel] at b
  linarith only [a,b,bill_le p X y x z h r c]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Interference
