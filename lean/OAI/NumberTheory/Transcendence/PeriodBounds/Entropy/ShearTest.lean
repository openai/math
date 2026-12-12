module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Control

/-!
# The shear test (§D4)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof

variable [Digit]

open OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv Hush

attribute [local instance] proveReading proveDefectLaw

lemma ok_displacement_neg {A : Arena} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    displacement (fun p => - f p) x y = displacement f x y := by
  unfold displacement
  rw [shear_neg]
  exact toll_symm ..

lemma disp_free {A : Arena} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    displacement f x y = 0 ↔ Free (x ⊠ y) (shear f) :=
  dist_eq_zero

lemma disp_nonneg {A : Arena} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    0 ≤ displacement f x y := dist_nonneg

lemma ok_defect_eq_zero_of_caps {A : Arena} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper l y) :
    defect f x y = 0 :=
  defect_eq_zero f x y (ok_fix_shear f hx hy)

lemma free_length {A : Arena} {X : Type} [AddCommGroup X] {x y : A X}
    (h : Free (x ⊠ y) (shear id)) : A.length y ≤ A.length x := by
  have h₀ : D y x = 0 := defect_eq_zero id x y h
  have h₁ : 0 ≤ D x y := defect_nonneg id y x
  linarith [D_sub x y]

lemma ok_Lower_le_length {A : Arena} {X : Type} {l : ℝ} {x : A X} (h : Lower l x) :
    l * width X ≤ A.length x := by
  have := A.alphabet x
  let := groupFor X
  rw [← A.length_anchor X l]
  apply free_length
  exact from_lower h id

lemma ok_Upper_length_le {A : Arena} {X : Type} [AddCommGroup X] {u : ℝ} {x : A X} (h : Upper u x) :
    A.length x ≤ u * width X := by
  have := A.alphabet x
  rw [← A.length_anchor X u]
  exact free_length (h id)

lemma ok_D_anchor (A : Arena) {X : Type} [AddCommGroup X] [Alphabet X] (t s : ℝ) :
    D (A.anchor X t) (A.anchor X s) = width X * max (t-s) 0 := by
  have zero {u v : ℝ} (h : u ≤ v) : D (A.anchor X u) (A.anchor X v) = 0 :=
    ok_defect_eq_zero_of_caps id (ok_Lower_mono (ok_lower_anchor A v) h)
      (ok_upper_anchor A u)
  rcases le_total t s with h | h
  · rw [zero h, max_eq_right (sub_nonpos.mpr h), mul_zero]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have k := D_sub (A.anchor X t) (A.anchor X s)
    rw [zero h, length_anchor, length_anchor] at k
    linarith

/-! ## Displacement estimate -/

lemma ok_displacement_sq_le {A : Arena} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) {l u : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
    displacement f x y ^ 2 ≤ 2 * (u-l) * defect f x y := by
  have := A.alphabet y
  have hs := sub_nonneg.mpr hl
  have hy' : Upper _ _ := ok_Upper_shift hy (-(u-l))
  rw [show u + -(u-l) = l by ring] at hy'
  have hfix := ok_fix_shear f hx hy'
  have hd :
      dist (run (shear f) (x ⊠ y)) (x ⊠ A.shift y (-(u-l))) ^ 2 =
        (u-l)^2 * width Y := by
    rw [← hfix, dist_run, dist_pack_left, dist_comm, A.dist_shift_sq]
    rw [dist_self]
    ring
  have h := dist_shift_right (run (shear f) (x ⊠ y)) x (A.shift y (-(u-l))) hs
  rw [A.shift_shift, neg_add_cancel, A.shift_zero, hd, length_shift] at h
  rw [displacement, defect_run_expr]
  linear_combination h

/-! ## Signed swap -/

section

variable {A : Arena} {X : Type}

/-- Three-gate circuit: forward, reverse inverse, forward. -/
def weave (g : Perm (X × X)) : Perm (X × X) :=
  let d := prodComm X X
  (g.trans (d.trans (g.symm.trans d))).trans g

lemma toll_weave (g : Perm (X × X)) (x y : A X) :
    toll (x ⊠ y) (weave g) ≤ 2 * toll (x ⊠ y) g + toll (y ⊠ x) g := by
  let b := (prodComm X X).trans (g.symm.trans (prodComm X X))
  have hb : toll (x ⊠ y) b = toll (y ⊠ x) g := calc
    _ = toll (y ⊠ x) g.symm := by
      -- the order of ingredients is exchanged
      apply toll_via
      · exact run_swap x y
      · intro; rfl
    _ = _ := toll_symm ..
  refine (toll_trans _ (g.trans b) g).trans ?_
  have ht := toll_trans (x ⊠ y) g b
  rw [hb] at ht
  linarith

variable [AddCommGroup X]

lemma signed (x y : A X) :
    dist y x ^ 2 + dist (run (Equiv.neg X) x) y ^ 2 ≤
      (2 * displacement id x y + displacement id y x) ^ 2 := by
  have h : run (weave (shear id)) (x ⊠ y) = y ⊠ run (Equiv.neg X) x := by
    state_circuit
    apply Equiv.ext
    intro p
    simp [weave]
    rfl
  rw [← sq_pack, ← h]
  exact pow_le_pow_left₀ dist_nonneg (toll_weave (shear id) x y) 2

end

lemma ok_dist_le_displacement {A : Arena} {X : Type} [AddCommGroup X] (x y : A X) :
    dist x y ≤ 2 * displacement id x y + displacement id y x := by
  have := disp_nonneg id x y
  have := disp_nonneg id y x
  rw [dist_comm]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (signed x y)

lemma one_way {A : Arena} {X : Type} [AddCommGroup X] {x y : A X} {l u : ℝ}
    (h : Free (x ⊠ y) (shear id)) (hy : Lower l y) (hx : Upper u x) (hlu : l ≤ u)
    (d : dist (run (Equiv.neg X) x) y = dist y x) :
    dist y x ^ 2 ≤ (u-l) * (A.length x - A.length y) := by
  have e : defect id y x = A.length x - A.length y := by
    have h₀ := defect_eq_zero id x y h
    rw [← D_sub, D, D, h₀, sub_zero]
  have s := signed x y
  rw [d, (disp_free ..).mpr h, mul_zero, zero_add] at s
  have ht := ok_displacement_sq_le id hy hx hlu
  rw [e] at ht
  linarith

lemma ok_Caps_dist_upper {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X]
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    dist x (A.anchor X u) ^ 2 ≤ (u-l) * (u * width X - A.length x) := by
  rw [← A.length_anchor X u]
  apply one_way (hx.upper id) hx.lower (ok_upper_anchor A u) hx.ordered
  rw [run_anchor, dist_comm]

lemma ok_Caps_dist_lower {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X]
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    dist x (A.anchor X l) ^ 2 ≤ (u-l) * (A.length x - l * width X) := by
  rw [← A.length_anchor X l, dist_comm]
  apply one_way (from_lower hx.lower id) (ok_lower_anchor A l) hx.upper hx.ordered
  rw [dist_comm, ← A.run_anchor (Equiv.neg X) l, dist_run, run_anchor]

lemma ok_Caps_eq_anchor {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X]
    {l : ℝ} {x : A X} (h : Caps l l x) :
    x = A.anchor X l := by
  have k := ok_Caps_dist_lower h
  rw [sub_self, zero_mul] at k
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm k (sq_nonneg _)))

/-! ## Perturbation estimates -/

/-- Refinement bounds defect in terms of area cost for sending the label-function:
the joint entropy of the target with that label-function is unchanged by shear. -/
lemma defect_le_sqrt {A : Arena} {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f : X → Y) (x : A X) (y : A Y) :
    defect f x y ≤ √(shannon f) * displacement f x y := by
  have := A.alphabet y
  have hr : Refines (Prod.map f (id : Y → Y)) Prod.snd :=
    fun _ _ h => congrArg (Prod.snd : Y × Y → Y) h
  have hs : entropy (x ⊠ y) (Prod.map f id) =
      entropy (run (shear f) (x ⊠ y)) (Prod.map f id) :=
    lineup_map (shear id) (e := shear f) rfl (fun _ => rfl)
  have h := entropy_refines_lip hr (x ⊠ y) (run (shear f) (x ⊠ y))
  rw [hs, total_right, shannon_prod, shannon_id, shannon_snd, add_sub_cancel_right,
    dist_comm] at h
  rw [defect_run_expr, displacement]
  linarith

lemma ok_defect_le {A : Arena} {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f : X → Y) {l u : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
    defect f x y ≤ 8 * (u-l) * shannon f := by
  have ht := sub_nonneg.mpr hl
  have hf := shannon_nonneg f
  calc
    _ ≤ 2 * (u-l) * shannon f := by
      rcases (defect_nonneg f x y).eq_or_lt with he | he
      · rw [← he]
        positivity
      apply le_of_mul_le_mul_right _ he
      rw [← pow_two]
      refine (pow_le_pow_left₀ he.le (defect_le_sqrt ..) 2).trans ?_
      rw [mul_pow, Real.sq_sqrt hf]
      linear_combination (shannon f) * ok_displacement_sq_le f hx hy hl
    _ ≤ _ := by gcongr; norm_num

lemma ok_defect_le_perturb {A : Arena} {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f g : X → Y) {l u : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
    defect f x y ≤ defect g x y + 8 * (u-l) * shannon (fun p => f p - g p) := by
  have := A.alphabet y
  have h := defect_add g (fun p => f p - g p) x y (A.anchor Y u)
  have k := ok_defect_le (fun p => f p - g p) hx (ok_upper_anchor A u) hl
  have hz : D y (A.anchor Y u) = 0 := defect_eq_zero _ _ _ (hy id)
  rw [hz, add_zero] at h
  simp only [add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl k)

lemma ok_entropy_le_perturb {A : Arena} {X K Y : Type} [Alphabet X] [AddCommGroup Y] [Alphabet Y]
    (e : X × Y ≃ Y × K) (f : X → Y)
    {l u : ℝ} {x : A X} {y : A Y} (hx : Lower l x) (hy : Caps l u y) :
    entropy (x ⊠ y) (fun p => (e p).1) ≤
    entropy (x ⊠ y) (fun p => p.2 - f p.1) +
      8 * (u-l) * shannon (fun p => (e p).1 - (p.2 - f p.1)) := by
  let z := A.anchor Y u
  let g (p : X × Y) := (e p).1 - (p.2 - f p.1)
  refine (entropy_key (x ⊠ y) z e g Equiv.addRight).trans ?_
  refine add_le_add (le_of_eq ?_) (ok_defect_le g (ok_Lower_pack hx hy.lower)
    (ok_upper_anchor A u) hy.ordered)
  have h := (free (hy.upper id)).inv
  have h' : x ⊠ run (shear id).symm (z ⊠ y) = x ⊠ z ⊠ y :=
    congrArg (x ⊠ ·) h.eq
  calc
    _ = entropy (x ⊠ run (shear id).symm (z ⊠ y)) (fun p => p.2.2 - f p.1) := by
      apply lineup
      · route_wires
      · intro p
        simp [g]
        abel
    _ = _ := by
      rw [h', ← entropy_pack_left (x ⊠ y) z]
      apply lineup
      · route_wires
      · intro; rfl

theorem proveControlLaw : ControlLaw where
  Lower_mono := @ok_Lower_mono _
  Upper_mono := @ok_Upper_mono _
  Caps_mono := @ok_Caps_mono _
  lower_pack := @ok_lower_pack _
  isClosed_lower := @ok_isClosed_lower _
  Lower_pack := @ok_Lower_pack _
  Lower_run := @ok_Lower_run _
  Lower_shift := @ok_Lower_shift _
  upper_pack := @ok_upper_pack _
  isClosed_upper := @ok_isClosed_upper _
  Upper_pack := @ok_Upper_pack _
  Upper_run := @ok_Upper_run _
  Upper_shift := @ok_Upper_shift _
  caps_pack := @ok_caps_pack _
  isClosed_caps := @ok_isClosed_caps _
  Caps_pack := @ok_Caps_pack _
  Caps_run := @ok_Caps_run _
  Caps_shift := @ok_Caps_shift _
  Lower_chord := @ok_Lower_chord _
  lower_wCenter := @ok_lower_wCenter _
  Upper_chord := @ok_Upper_chord _
  upper_wCenter := @ok_upper_wCenter _
  Caps_chord := @ok_Caps_chord _
  caps_wCenter := @ok_caps_wCenter _
  lower_iff := @ok_lower_iff _
  upper_iff := @ok_upper_iff _
  lower_anchor := @ok_lower_anchor _
  upper_anchor := @ok_upper_anchor _
  caps_anchor := @ok_caps_anchor _
  lower_read := @ok_lower_read _
  Lower_le_length := @ok_Lower_le_length _
  Upper_length_le := @ok_Upper_length_le _
  displacement_sq_le := @ok_displacement_sq_le _
  fix_shear := @ok_fix_shear _
  defect_eq_zero_of_caps := @ok_defect_eq_zero_of_caps _
  defect_le := @ok_defect_le _
  defect_le_perturb := @ok_defect_le_perturb _
  D_anchor := @ok_D_anchor _
  Caps_eq_anchor := @ok_Caps_eq_anchor _
  entropy_le_perturb := @ok_entropy_le_perturb _
  dist_le_displacement := @ok_dist_le_displacement _
  Caps_dist_lower := @ok_Caps_dist_lower _
  Caps_dist_upper := @ok_Caps_dist_upper _
  displacement_neg := @ok_displacement_neg _

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof
