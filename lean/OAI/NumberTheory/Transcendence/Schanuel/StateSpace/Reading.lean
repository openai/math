module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

/-!
# Reading entropy laws (§D2)
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

section
variable (A : StateSpace) {X Y Z W : Type} [Alphabet X]

lemma entropy_eq_bus (x : A X) (f : X → Y) :
    entropy x f = (A.readRay f).bus x := rfl

lemma ray_congr {f : X → Y} {g : X → Z} (h : Refines f g) (h' : Refines g f) :
    A.readRay f = A.readRay g := by
  refine Ray.ext fun t => ?_
  have := A.dist_read_of_refines h (t := (t : ℝ)) t.2
  rw [shannon_eq h h', sub_self, mul_zero, sq_eq_zero_iff, dist_eq_zero] at this
  exact this

lemma ray_prod [Alphabet Z] (f : X → Y) (g : Z → W) :
    A.readRay (Prod.map f g) = (A.readRay f).pack (A.readRay g) :=
  Ray.ext fun t => A.read_pair f g t.2

lemma ray_const (c : Y) (t : ℝ≥0) :
    A.readRay (fun _ : X => c) t = A.anchor X 0 := by
  have := (A.readRay (fun _ : X => c)).dist_eq t 0
  simpa using this

lemma ray_left [Alphabet Z] (f : X → Y) :
    A.readRay (fun p : X × Z => f p.1) = (A.readRay f).pack (A.readRay fun _ => ()) := by
  rw [← ray_prod]
  apply ray_congr
  · exact fun _ _ h => Prod.ext h rfl
  · exact fun _ _ h => congrArg Prod.fst h

lemma ray_right [Alphabet Z] (f : X → Y) :
    A.readRay (fun p : Z × X => f p.2) = (A.readRay fun _ => ()).pack (A.readRay f) := by
  rw [← ray_prod]
  apply ray_congr
  · exact fun _ _ h => Prod.ext rfl h
  · exact fun _ _ h => congrArg Prod.snd h

lemma ray_run [Alphabet Y] (e : X ≃ Y) (f : Y → Z) :
    A.readRay f = (A.readRay (fun p => f (e p))).map (isometry_run e) := by
  refine Ray.ext fun t => ?_
  change A.read f t = run e _
  rw [readRay_apply, A.run_read e _ t.coe_nonneg]
  congr 1
  ext
  simp

lemma flow_const (t : ℝ≥0) (c : Y) (x : A X) :
    (A.readRay (fun _ : X => c)).flow t x = x := by
  symm
  apply dist_eq_zero.mp
  simp

lemma flow_id (t : ℝ≥0) (x : A X) :
    (A.readRay (@id X)).flow t x = A.shift x t := by
  rw [readRay_id, A.shift_def, Line.shift_pos]

lemma flow_fst [Alphabet Y] (t : ℝ≥0) (x : A X) (y : A Y) :
    (A.readRay Prod.fst).flow t (x ⊠ y) = A.shift x t ⊠ y := by
  rw [ray_left _ (fun x => x), Ray.flow_pack, flow_const, ← flow_id]
  rfl

lemma flow_snd [Alphabet Y] (t : ℝ≥0) (x : A X) (y : A Y) :
    (A.readRay Prod.snd).flow t (x ⊠ y) = x ⊠ A.shift y t := by
  rw [ray_right _ (fun x => x), Ray.flow_pack, flow_const, ← flow_id]
  rfl

end

lemma ok_entropy_congr {A : StateSpace} {X Y Z : Type} (x : A X) {f : X → Y} {g : X → Z}
    (h : Refines f g) (h' : Refines g f) :
    entropy x f = entropy x g := by
  have := A.alphabet x
  rw [entropy_eq_bus, entropy_eq_bus, ray_congr A h h']

lemma ok_entropy_id {A : StateSpace} {X : Type} (x : A X) :
    entropy x id = - A.length x := by
  have := A.alphabet x
  rw [entropy_eq_bus, readRay_id, length_def, neg_neg]

lemma ok_entropy_const {A : StateSpace} {X Y : Type} (x : A X) (c : Y) :
    entropy x (fun _ => c) = 0 := by
  have := A.alphabet x
  simp [entropy_eq_bus, Ray.bus]

lemma ok_lipschitz_entropy {A : StateSpace} {X Y : Type} [Alphabet X] (f : X → Y) :
    LipschitzWith ⟨√(shannon f), Real.sqrt_nonneg _⟩ (fun x : A X => entropy x f) :=
  (A.readRay f).lipschitz_bus

lemma ok_continuous_entropy {A : StateSpace} {X Y : Type} (f : X → Y) :
    Continuous (fun x : A X => entropy x f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have := A.alphabet x
  exact (ok_lipschitz_entropy f).continuous.continuousAt

lemma ok_entropy_chord {A : StateSpace} {X Y : Type} (x y : A X) (t : I) (f : X → Y) :
    entropy (chord x y t) f ≤ (1 - t : ℝ) * entropy x f + t * entropy y f := by
  have := A.alphabet x
  exact (A.readRay f).bus_chord x y t

lemma ok_entropy_wCenter {A : StateSpace} {X Y : Type} (x : C(Circle,A X)) (f : X → Y) :
    entropy (wCenter x) f ≤ ∫ z, entropy (x z) f ∂circleMeasure := by
  have := A.alphabet (wCenter x)
  exact (A.readRay f).bus_wCenter x

lemma ok_entropy_run {A : StateSpace} {X Y Z : Type} (e : X ≃ Y) (x : A X) (f : Y → Z) :
    entropy (run e x) f = entropy x (fun z => f (e z)) := by
  have := A.alphabet x
  have := A.alphabet (run e x)
  rw [entropy_eq_bus, entropy_eq_bus, ray_run A e f, Ray.bus_map]

lemma ok_entropy_pack {A : StateSpace} {X Y Z W : Type} (x : A X) (y : A Y) (f : X → Z) (g : Y → W) :
    entropy (x ⊠ y) (Prod.map f g) = entropy x f + entropy y g := by
  have := A.alphabet x
  have := A.alphabet y
  rw [entropy_eq_bus, entropy_eq_bus, entropy_eq_bus, ray_prod, Ray.bus_pack]

lemma ok_entropy_pack_left {A : StateSpace} {X Y Z : Type} (x : A X) (y : A Y) (f : X → Z) :
    entropy (x ⊠ y) (fun p => f p.1) = entropy x f := by
  have := A.alphabet x
  have := A.alphabet y
  rw [entropy_eq_bus, ray_left, Ray.bus_pack, ← entropy_eq_bus,
    ← entropy_eq_bus, ok_entropy_const, add_zero]

lemma ok_entropy_pack_right {A : StateSpace} {X Y Z : Type} (x : A X) (y : A Y) (f : Y → Z) :
    entropy (x ⊠ y) (fun p => f p.2) = entropy y f := by
  have := A.alphabet x
  have := A.alphabet y
  rw [entropy_eq_bus, ray_right, Ray.bus_pack, ← entropy_eq_bus,
    ← entropy_eq_bus, ok_entropy_const, zero_add]

lemma ok_dist_shift_left {A : StateSpace} {X Y : Type}
    (z : A (X × Y)) (x : A X) (y : A Y) {s : ℝ} (hs : 0 ≤ s) :
    dist z (A.shift x s ⊠ y) ^ 2 ≤ dist z (x ⊠ y) ^ 2 +
    2 * s * (entropy z Prod.fst + A.length x) + s ^ 2 * width X := by
  have := A.alphabet x
  have := A.alphabet y
  obtain ⟨t,rfl⟩ : ∃ t : ℝ≥0, s = t := ⟨⟨s,hs⟩,rfl⟩
  have h := (A.readRay Prod.fst).evi t (x ⊠ y) z
  have hp : entropy (x ⊠ y) Prod.fst = entropy x id :=
    ok_entropy_pack_left x y id
  rw [flow_fst, ← entropy_eq_bus, ← entropy_eq_bus, hp, ok_entropy_id,
    sub_neg_eq_add, readRay_speed, shannon_fst, mul_pow, Real.sq_sqrt (width_nonneg _)] at h
  rw [dist_comm z, dist_comm z]
  exact h

lemma ok_dist_shift_right {A : StateSpace} {X Y : Type}
    (z : A (X × Y)) (x : A X) (y : A Y) {s : ℝ} (hs : 0 ≤ s) :
    dist z (x ⊠ A.shift y s) ^ 2 ≤ dist z (x ⊠ y) ^ 2 +
    2 * s * (entropy z Prod.snd + A.length y) + s ^ 2 * width Y := by
  have := A.alphabet x
  have := A.alphabet y
  obtain ⟨t,rfl⟩ : ∃ t : ℝ≥0, s = t := ⟨⟨s,hs⟩,rfl⟩
  have h := (A.readRay Prod.snd).evi t (x ⊠ y) z
  have hp : entropy (x ⊠ y) Prod.snd = entropy y id :=
    ok_entropy_pack_right x y id
  rw [flow_snd, ← entropy_eq_bus, ← entropy_eq_bus, hp, ok_entropy_id,
    sub_neg_eq_add, readRay_speed, shannon_snd, mul_pow, Real.sq_sqrt (width_nonneg _)] at h
  rw [dist_comm z, dist_comm z]
  exact h

/-! ## Scaled distance potentials -/

lemma compare (c : ℝ) {a b : ℝ} (h : ∀ t : ℝ≥0, 2 * t * a ≤ 2 * t * b + c) : a ≤ b := by
  by_contra! hs
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (2*(a-b)))
  have := (div_lt_iff₀ (by linarith : 0 < 2*(a-b))).mp hn
  have ht := h n
  push_cast at ht
  linarith

section

variable {A : StateSpace} {X Y : Type} [Alphabet X]

def zeroSq (x : A X) : ℝ := dist x (A.anchor X 0) ^ 2

def pot (x y : A X) : ℝ := dist x y ^ 2 - zeroSq y - zeroSq x

lemma pot_read_lower (x : A X) (f : X → Y) (t : ℝ≥0) :
    2 * t * entropy x f - zeroSq x ≤ pot x (A.readRay f t) := by
  rw [pot, zeroSq, zeroSq,
    ← show A.readRay f 0 = A.anchor X 0 by simp,
    dist_comm (A.readRay f t) (A.readRay f 0), Ray.dist_zero, entropy_eq_bus]
  linear_combination (A.readRay f).dist_sq_lower x t

lemma pot_read_upper (x : A X) (f : X → Y) (t : ℝ≥0) :
    pot x (A.readRay f t) ≤ 2 * t * entropy x f := by
  rw [pot, zeroSq, zeroSq, ← show A.readRay f 0 = A.anchor X 0 by simp,
    dist_comm (A.readRay f t) (A.readRay f 0), Ray.dist_zero, entropy_eq_bus]
  linear_combination (A.readRay f).dist_sq_upper x t

lemma pot_comm (x y : A X) : pot x y = pot y x := by
  rw [pot, pot, dist_comm]
  ring

lemma pot_shift (x y : A X) (s : ℝ) :
    pot (A.shift x s) y = pot x y - 2 * s * A.length y := by
  simp only [pot, zeroSq, dist_shift_sq, length_anchor]
  ring

end

lemma ok_entropy_shift {A : StateSpace} {X Y : Type} [Alphabet X] (x : A X) (s : ℝ) (f : X → Y) :
    entropy (A.shift x s) f = entropy x f - s * shannon f := by
  apply le_antisymm
  · apply compare (zeroSq (A.shift x s))
    intro t
    have h := pot_read_lower (A.shift x s) f t
    rw [pot_shift, show A.length (A.readRay f t) = _ from A.length_read f t.coe_nonneg] at h
    linear_combination h + pot_read_upper x f t
  · apply compare (zeroSq x)
    intro t
    have h := pot_read_upper (A.shift x s) f t
    rw [pot_shift, show A.length (A.readRay f t) = _ from A.length_read f t.coe_nonneg] at h
    linear_combination h + pot_read_lower x f t

lemma ok_entropy_anchor (A : StateSpace) {X Y : Type} [Alphabet X] (s : ℝ) (f : X → Y) :
    entropy (A.anchor X s) f = -s * shannon f := by
  have h : entropy (A.anchor X 0) f = 0 := by
    simpa [entropy_eq_bus] using (A.readRay f).bus_ray 0
  simpa [h] using ok_entropy_shift (A.anchor X 0) s f

lemma ok_entropy_refines_lip {A : StateSpace} {X Y Z : Type} [Alphabet X]
    {f : X → Y} {g : X → Z} (h : Refines f g) (x y : A X) :
    entropy x f - entropy x g ≤ entropy y f - entropy y g +
    √(shannon f - shannon g) * dist x y := by
  apply compare (zeroSq x + zeroSq y)
  intro t
  have d : dist (A.readRay g t) (A.readRay f t) = t * √(shannon f - shannon g) := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_comm, readRay_apply, readRay_apply, A.dist_read_of_refines h t.coe_nonneg,
      mul_pow, Real.sq_sqrt (sub_nonneg.mpr (shannon_mono h))]
  have hp (z w : A X) :
      2 * cross x y z w = pot x w + pot y z - pot x z - pot y w := by
    unfold pot cross
    ring
  have k := cross_le x y (A.readRay g t) (A.readRay f t)
  rw [d] at k
  linear_combination pot_read_lower x f t + pot_read_lower y g t +
    pot_read_upper x g t + pot_read_upper y f t + 2 * k -
    hp (A.readRay g t) (A.readRay f t)

/-! ## Subadditivity on product coordinates -/

section

variable {A : StateSpace} {X Y : Type} [Alphabet X]

/-- MidpointBound in a triangle with flat variance identity at the origin. -/
structure FlatHalf (a b m : A X) : Prop where
  chord_eq : chord a b halfTime = m
  sq : zeroSq m = zeroSq a / 2 + zeroSq b / 2 - dist a b ^ 2 / 4

lemma FlatHalf.le {a b m : A X} (h : FlatHalf a b m) (x : A X) :
    pot x m ≤ (pot x a + pot x b) / 2 := by
  unfold pot
  have H := cn a b halfTime x
  rw [coe_halfTime, h.chord_eq] at H
  linear_combination H - h.sq

lemma zeroSq_pack [Alphabet Y] (a : A X) (b : A Y) :
    zeroSq (a ⊠ b) = zeroSq a + zeroSq b := by
  unfold zeroSq
  rw [anchor_prod, sq_pack]

lemma FlatHalf.pack [Alphabet Y] {a b m : A X} {c d n : A Y}
    (h : FlatHalf a b m) (k : FlatHalf c d n) :
    FlatHalf (a ⊠ c) (b ⊠ d) (m ⊠ n) where
  chord_eq := by rw [chord_pack, h.chord_eq, k.chord_eq]
  sq := by
    rw [zeroSq_pack, zeroSq_pack, zeroSq_pack, sq_pack, h.sq, k.sq]
    ring

lemma FlatHalf.refl (x : A X) : FlatHalf x x x where
  chord_eq := by simp
  sq := by rw [dist_self]; ring

lemma FlatHalf.symm {a b m : A X} (h : FlatHalf a b m) : FlatHalf b a m where
  chord_eq := by rw [chord_halfTime_symm, h.chord_eq]
  sq := by rw [h.sq, dist_comm]; ring

lemma flat_anchor (A : StateSpace) (X : Type) [Alphabet X] (t : ℝ≥0) :
    FlatHalf (A.anchor X (t + t)) (A.anchor X 0) (A.anchor X t) where
  chord_eq := by
    symm
    apply eq_chord <;>
      simp [dist_anchor, abs_of_nonneg (add_nonneg t.coe_nonneg t.coe_nonneg)] <;> linarith
  sq := by
    simp only [zeroSq, dist_anchor_sq]
    ring

variable [Alphabet Y]

lemma ray_fst (A : StateSpace) (t : ℝ≥0) :
    A.readRay Prod.fst t = A.anchor X t ⊠ A.anchor Y 0 := by
  change A.readRay (fun p : X × Y => id p.1) t = _
  rw [ray_left A id, Ray.pack_apply, readRay_id, ray_const]
  rfl

lemma ray_snd (A : StateSpace) (t : ℝ≥0) :
    A.readRay Prod.snd t = A.anchor X 0 ⊠ A.anchor Y t := by
  change A.readRay (fun p : X × Y => id p.2) t = _
  rw [ray_right A id, Ray.pack_apply, readRay_id, ray_const]
  rfl

lemma flat_axes (A : StateSpace) (t : ℝ≥0) :
    FlatHalf (A.readRay Prod.fst (t+t)) (A.readRay Prod.snd (t+t)) (A.anchor (X × Y) t) := by
  rw [ray_fst, ray_snd, anchor_prod, NNReal.coe_add]
  exact (flat_anchor A X t).pack (flat_anchor A Y t).symm

variable {Z : Type} [Alphabet Z]

lemma on_pair (x : A ((X × Y) × Z)) :
    entropy x Prod.fst ≤ entropy x (fun p => p.1.1) + entropy x (fun p => p.1.2) := by
  apply compare (zeroSq x)
  intro t
  have flat : FlatHalf
      (A.readRay (fun p : (X × Y) × Z => p.1.1) (t+t))
      (A.readRay (fun p => p.1.2) (t+t))
      (A.readRay Prod.fst t) := by
    rw [ray_left _ Prod.fst, ray_left _ Prod.snd, Ray.pack_apply, Ray.pack_apply,
      ray_const, ray_fst _ t]
    exact (flat_axes A t).pack (.refl _)
  have h₁ := pot_read_upper x (fun p => p.1.1) (t+t)
  have h₂ := pot_read_upper x (fun p => p.1.2) (t+t)
  rw [NNReal.coe_add] at h₁ h₂
  linear_combination pot_read_lower x Prod.fst t + flat.le x + h₁ / 2 + h₂ / 2

lemma with_total (x : A ((X × Y) × Z)) :
    entropy x Prod.snd - A.length x ≤
    entropy x (Prod.map Prod.fst id) + entropy x (Prod.map Prod.snd id) := by
  apply compare (zeroSq x)
  intro t
  have flat : FlatHalf
      (A.readRay (Prod.map Prod.fst id) (t+t))
      (A.readRay (Prod.map Prod.snd id) (t+t))
      (A.shift (A.readRay (Prod.snd : (X × Y) × Z → Z) t) t) := by
    rw [ray_prod, ray_prod, readRay_id, Ray.pack_apply, Ray.pack_apply,
      Line.pos_apply, anchorLine_apply, NNReal.coe_add,
      ray_snd _ t, shift_pack, shift_anchor, shift_anchor, zero_add]
    exact (flat_axes A t).pack (.refl _)
  have h := flat.le x
  rw [pot_comm x (A.shift _ _), pot_shift, pot_comm _ x] at h
  have h₁ := pot_read_upper x (Prod.map Prod.fst id) (t+t)
  have h₂ := pot_read_upper x (Prod.map Prod.snd id) (t+t)
  rw [NNReal.coe_add] at h₁ h₂
  linear_combination pot_read_lower x Prod.snd t + h + h₁ / 2 + h₂ / 2

end

lemma ok_entropy_pair_le {A : StateSpace} {X Y Z W : Type} (x : A X) (e : X ≃ (Y × Z) × W) :
    entropy x (fun p => (e p).1) ≤
    entropy x (fun p => (e p).1.1) + entropy x (fun p => (e p).1.2) := by
  obtain ⟨_,_⟩ := alphabets (run e x)
  obtain ⟨_,_⟩ := alphabets (A.anchor (Y × Z) 0)
  have h := on_pair (run e x)
  rw [ok_entropy_run, ok_entropy_run, ok_entropy_run] at h
  exact h

lemma ok_entropy_total_le {A : StateSpace} {X Y Z W : Type} (x : A X) (e : X ≃ (Y × Z) × W) :
    entropy x (fun p => (e p).2) - A.length x ≤
    entropy x (fun p => ((e p).1.1, (e p).2)) +
      entropy x (fun p => ((e p).1.2, (e p).2)) := by
  obtain ⟨_,_⟩ := alphabets (run e x)
  obtain ⟨_,_⟩ := alphabets (A.anchor (Y × Z) 0)
  have h := with_total (run e x)
  rw [ok_entropy_run, length_run, ok_entropy_run, ok_entropy_run] at h
  exact h

lemma total_entropy {A : StateSpace} {X Y : Type} (x : A X) (e : X ≃ Y) :
    entropy x e = - A.length x := by
  rw [← ok_entropy_id]
  exact ok_entropy_congr x (Refines.of_injective e.injective) .id

lemma ok_entropy_axes {A : StateSpace} {X Q K : Type} (x : A X) (e : X ≃ Q × K) :
    - A.length x ≤ entropy x (fun p => (e p).1) + entropy x (fun p => (e p).2) := by
  rw [← total_entropy x e]
  exact ok_entropy_pair_le x (e.trans (allQ _))

theorem proveReading : Reading where
  entropy_congr := @ok_entropy_congr
  entropy_id := @ok_entropy_id
  entropy_const := @ok_entropy_const
  entropy_anchor := @ok_entropy_anchor
  lipschitz_entropy := @ok_lipschitz_entropy
  continuous_entropy := @ok_continuous_entropy
  entropy_shift := @ok_entropy_shift
  entropy_chord := @ok_entropy_chord
  entropy_wCenter := @ok_entropy_wCenter
  entropy_pack := @ok_entropy_pack
  entropy_pack_left := @ok_entropy_pack_left
  entropy_pack_right := @ok_entropy_pack_right
  entropy_run := @ok_entropy_run
  entropy_refines_lip := @ok_entropy_refines_lip
  entropy_pair_le := @ok_entropy_pair_le
  entropy_total_le := @ok_entropy_total_le
  entropy_axes := @ok_entropy_axes
  dist_shift_left := @ok_dist_shift_left
  dist_shift_right := @ok_dist_shift_right

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
