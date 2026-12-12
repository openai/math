module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Defect
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ClosedBounds

/-!
# Control tests for lower and upper caps (§D4)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof

variable [Digit]

open OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv Hush

attribute [local instance] proveReading proveDefectLaw

section
variable {A : Arena} {X Y Z W : Type}

lemma from_lower [AddCommGroup Y] [Alphabet Y] {l : ℝ} {x : A X} (h : Lower l x)
    (f : X → Y) : Free (x ⊠ A.anchor Y l) (shear f) := h _

end

lemma ok_fix_shear {A : Arena} {X Y : Type} [AddCommGroup Y] (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper l y) :
    run (shear f) (x ⊠ y) = x ⊠ y := by
  have := A.alphabet y
  exact relay (A.anchor Y l) f (from_lower hx f) (hy id)

/-! ## One-gate tests -/

lemma ok_lower_anchor (A : Arena) {X : Type} [Alphabet X] (t : ℝ) :
    Lower t (A.anchor X t) := by
  intro Y _ _ f
  rw [← anchor_prod, run_anchor]

lemma ok_upper_anchor (A : Arena) {X : Type} [AddCommGroup X] [Alphabet X] (t : ℝ) :
    Upper t (A.anchor X t) := by
  intro Y _ f
  rw [← anchor_prod, run_anchor]

lemma ok_upper_iff {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X] (u : ℝ) (x : A X) :
    Upper u x ↔ run (shear id) (A.anchor X u ⊠ x) = A.anchor X u ⊠ x := by
  refine ⟨fun h => h id, ?_⟩
  intro h Y _ f
  exact relay _ f (ok_upper_anchor A u f) h

lemma echo_action {A : Arena} {X J Y : Type}
    [Alphabet J] [AddCommGroup J] [Alphabet Y]
    {l : ℝ} {x : A X} (i : X → J) (b : J → Perm Y)
    (h : Free (x ⊠ A.anchor J l) (shear i))
    (add : ∀ r t q, b (r+t) q = b r (b t q)) :
    Free (x ⊠ A.anchor Y l) (byKey (b ∘ i)) := by
  apply echo (A.anchor J l) (fun p => i p.1) (fun j => prodCongr (.refl X) (b j))
  · apply (h.pad (A.anchor Y l)).via
    · route_wires
    · intro; rfl
  · have k : Free (A.anchor J l ⊠ A.anchor Y l) (byKey b) := by
      rw [Free, ← anchor_prod, run_anchor]
    apply (k.pad x).via
    · route_wires
    · intro; rfl
  · exact fun r t q => Prod.ext rfl (add ..)
  · intros; rfl
  · intro; rfl

open scoped Alphabet in
lemma ok_lower_iff {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X] (l : ℝ) (x : A X) :
    Lower l x ↔ run (shear id) (x ⊠ A.anchor X l) = x ⊠ A.anchor X l := by
  refine ⟨fun h => from_lower h id, ?_⟩
  intro h Y _ _ f
  let T := X → Y
  -- Rotate the table using the control.
  let R (j : X) : Perm T := arrowCongr (Equiv.subRight j) (.refl Y)
  have rot := echo_action id R (free h) (by
    intros; funext
    simp [T,R, add_assoc])
  have const : Free (x ⊠ A.anchor T l) (prodCongr (.refl _) (Equiv.subRight f)) :=
    Free.pack (run_id x) (A.run_anchor _ _)
  -- Conjugate translation by rotation, fixing the enlarged thermal state.
  let i (p : X) : T := fun q => f (q + p)
  have fill : Free (x ⊠ A.anchor T l) (shear i) := by
    apply (rot.inv.trans (const.trans rot)).same
    intro p
    refine Prod.ext rfl ?_
    funext
    simp [T,i,R]
  -- Evaluate at 0.
  apply Free.eq
  apply (echo_action i (fun t => Equiv.subRight (t 0)) fill ?_).same
  · intro p
    simp [i]
  · simp [T,sub_sub, add_comm]

/-! ## Tensor products -/

section
variable {A : Arena} {X Y Z W : Type}

lemma shuffle (x : A X) (y : A Y) (z : A Z) (w : A W) :
    run (prodProdProdComm ..) ((x ⊠ y) ⊠ z ⊠ w) = (x ⊠ z) ⊠ y ⊠ w := by
  state_circuit
  exact Equiv.ext fun _ => rfl

lemma pack_eq (x x' : A X) (y y' : A Y) :
    x ⊠ y = x' ⊠ y' ↔ x = x' ∧ y = y' := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, sq_pack,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp

variable [AddCommGroup X] [AddCommGroup Y]

lemma shear_id_pack (x x' : A X) (y y' : A Y) :
    run (shear id) ((x ⊠ y) ⊠ x' ⊠ y') = (x ⊠ y) ⊠ x' ⊠ y' ↔
    run (shear id) (x ⊠ x') = x ⊠ x' ∧ run (shear id) (y ⊠ y') = y ⊠ y' := by
  let d := prodCongr (shear (@id X)) (shear (@id Y))
  rw [← (run_injective (prodProdProdComm ..)).eq_iff,
    run_conjugate (h := d) (shuffle x y x' y') ?_,
    shuffle, run_prod, pack_eq]
  intro; rfl

end

lemma ok_lower_pack {A : Arena} {X Y : Type} (l : ℝ) (x : A X) (y : A Y) :
    Lower l (x ⊠ y) ↔ Lower l x ∧ Lower l y := by
  have := A.alphabet x
  have := A.alphabet y
  let := groupFor X
  let := groupFor Y
  rw [ok_lower_iff, ok_lower_iff, ok_lower_iff, anchor_prod, shear_id_pack]

lemma ok_upper_pack {A : Arena} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (t : ℝ) (x : A X) (y : A Y) :
    Upper t (x ⊠ y) ↔ Upper t x ∧ Upper t y := by
  have := A.alphabet x
  have := A.alphabet y
  rw [ok_upper_iff, ok_upper_iff, ok_upper_iff, anchor_prod, shear_id_pack]

lemma caps_iff {A : Arena} {X : Type} [AddCommGroup X] (x : A X) (l u : ℝ) :
    Caps l u x ↔ l ≤ u ∧ Lower l x ∧ Upper u x :=
  ⟨fun h => ⟨h.ordered, h.lower, h.upper⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma ok_caps_pack {A : Arena} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (l u : ℝ) (x : A X) (y : A Y) :
    Caps l u (x ⊠ y) ↔ Caps l u x ∧ Caps l u y := by
  rw [caps_iff, caps_iff, caps_iff, ok_lower_pack, ok_upper_pack]
  tauto

lemma ok_Lower_pack {A : Arena} {X Y : Type}
    {t : ℝ} {x : A X} {y : A Y} (hx : Lower t x) (hy : Lower t y) :
    Lower t (x ⊠ y) :=
  (ok_lower_pack ..).mpr ⟨hx,hy⟩

lemma ok_Upper_pack {A : Arena} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : ℝ} {x : A X} {y : A Y} (hx : Upper t x) (hy : Upper t y) :
    Upper t (x ⊠ y) :=
  (ok_upper_pack ..).mpr ⟨hx,hy⟩

lemma ok_Caps_pack {A : Arena} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {l u : ℝ} {x : A X} {y : A Y} (hx : Caps l u x) (hy : Caps l u y) :
    Caps l u (x ⊠ y) :=
  (ok_caps_pack ..).mpr ⟨hx,hy⟩

/-! ## Waves: asymptotic flow towards readings -/

section

variable {A : Arena} {X Y Z W : Type}

def wave (f : X → Y) (s : ℝ≥0) (x : A X) : A X :=
  letI := A.alphabet x
  (A.readRay f).flow s x

lemma wave_eq [Alphabet X] (f : X → Y) (s : ℝ≥0) (x : A X) :
    wave f s x = (A.readRay f).flow s x := rfl

lemma wave_contract (f : X → Y) (s : ℝ≥0) (x y : A X) :
    dist (wave f s x) (wave f s y) ≤ dist x y :=
  letI := A.alphabet x
  (A.readRay f).dist_flow_le s x y

lemma wave_prod (f : X → Y) (g : Z → W) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (Prod.map f g) s (x ⊠ z) = wave f s x ⊠ wave g s z := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_prod, Ray.flow_pack]
  rfl

lemma wave_left (f : X → Y) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (fun p => f p.1) s (x ⊠ z) = wave f s x ⊠ z := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_left, Ray.flow_pack, flow_const]
  rfl

lemma wave_id (s : ℝ≥0) (x : A X) :
    wave id s x = A.shift x s :=
  letI := A.alphabet x
  flow_id A s x

lemma wave_fst (s : ℝ≥0) (x : A X) (y : A Y) :
    wave Prod.fst s (x ⊠ y) = A.shift x s ⊠ y :=
  letI := A.alphabet x
  letI := A.alphabet y
  flow_fst A s x y

lemma wave_right (f : X → Y) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (fun p => f p.2) s (z ⊠ x) = z ⊠ wave f s x := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_right, Ray.flow_pack, flow_const]
  rfl

lemma run_wave (s : ℝ≥0) (x : A X) {f : X → Z} {g : Y → W}
    {e : X ≃ Y} (d : Z ≃ W) (k : ∀ p, g (e p) = d (f p)) :
    run e (wave f s x) = wave g s (run e x) := by
  have := A.alphabet x
  have := A.alphabet (run e x)
  have h : A.readRay (fun p => g (e p)) = A.readRay f := by
    apply ray_congr
    · intro p q h
      dsimp only at h
      rw [k, k] at h
      exact d.injective h
    · intro p q h
      dsimp only
      rw [k, k, h]
  rw [wave_eq, wave_eq, ray_run A e g, h, Ray.flow_map]

lemma _root_.OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Hush.Free.wave {x : A X} {e : Perm X} (h : Free x e) (f : X → Y) (s : ℝ≥0)
    (d : Perm Y) (k : ∀ p, f (e p) = d (f p)) :
    Free (wave f s x) e := by
  rw [Free, run_wave _ _ d k, h.eq]

lemma toll_wave (x : A X) (e : Perm X) (f : X → Y) (s : ℝ≥0) (d : Perm Y)
    (k : ∀ p, f (e p) = d (f p)) :
    toll (wave f s x) e ≤ toll x e := by
  rw [toll, run_wave _ _ d k]
  apply wave_contract

lemma free_shift (x : A X) (e : Perm X) (s : ℝ) :
    Free (A.shift x s) e ↔ Free x e := by
  rw [free_toll, toll, run_shift, dist_shift_shift, dist_eq_zero]
  rfl

end

/-! ## Cap transport -/

lemma ok_lower_read (A : Arena) {X Y : Type} [Alphabet X] (f : X → Y) {t : ℝ} (ht : 0 ≤ t) :
    Lower 0 (A.read f t) := by
  intro Z _ _ g
  let s : ℝ≥0 := ⟨t,ht⟩
  have : wave f s (A.anchor X 0) = A.read f t := by
    simpa [wave_eq] using! (A.readRay f).flow_ray 0 s
  rw [← this, ← wave_left]
  apply (free (ok_lower_anchor A 0 g)).wave _ _ (Equiv.refl Y)
  intro; rfl

lemma ok_Lower_shift {A : Arena} {X : Type} {t : ℝ} {x : A X} (hx : Lower t x) (s : ℝ) :
    Lower (t+s) (A.shift x s) := by
  intro Y _ _ f
  rw [← shift_anchor, ← shift_pack]
  exact (free_shift ..).mpr (hx f)

lemma ok_Upper_shift {A : Arena} {X : Type} [AddCommGroup X] {t : ℝ} {x : A X} (hx : Upper t x) (s : ℝ) :
    Upper (t+s) (A.shift x s) := by
  intro Y _ f
  rw [← shift_anchor, ← shift_pack]
  exact (free_shift ..).mpr (hx f)

lemma ok_Caps_shift {A : Arena} {X : Type} [AddCommGroup X]
    {l u : ℝ} {x : A X} (hx : Caps l u x) (s : ℝ) :
    Caps (l+s) (u+s) (A.shift x s) :=
  ⟨by linarith [hx.ordered], ok_Lower_shift hx.lower s, ok_Upper_shift hx.upper s⟩

lemma ok_Lower_mono {A : Arena} {X : Type} {l k : ℝ} {x : A X} (h : Lower l x) (hk : k ≤ l) :
    Lower k x := by
  intro Y _ _ f
  let s : ℝ≥0 := ⟨l-k, sub_nonneg.mpr hk⟩
  apply (free_shift _ _ s).mp
  rw [shift_pack, shift_anchor, show k + (s : ℝ) = l by change k + (l-k) = _; ring,
    ← wave_fst]
  exact (free (h f)).wave _ _ (Equiv.refl X) (fun _ => rfl)

lemma ok_Upper_mono {A : Arena} {X : Type} [AddCommGroup X]
    {u k : ℝ} {x : A X} (h : Upper u x) (hk : u ≤ k) :
    Upper k x := by
  intro Y _ f
  let s : ℝ≥0 := ⟨k-u, sub_nonneg.mpr hk⟩
  have he : k = u + (s : ℝ) := by change k = u + (k-u); ring
  rw [he, ← shift_anchor, ← wave_fst]
  exact (free (h f)).wave _ _ (Equiv.refl Y) (fun _ => rfl)

lemma ok_Caps_mono {A : Arena} {X : Type} [AddCommGroup X]
    {l u l' u' : ℝ} {x : A X} (h : Caps l u x) (hl : l' ≤ l) (hu : u ≤ u') :
    Caps l' u' x :=
  ⟨hl.trans (h.ordered.trans hu), ok_Lower_mono h.lower hl, ok_Upper_mono h.upper hu⟩

lemma ok_caps_anchor (A : Arena) {X : Type} [AddCommGroup X] [Alphabet X]
    {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Caps l u (A.anchor X t) :=
  ⟨hl.trans hu, ok_Lower_mono (ok_lower_anchor A t) hl, ok_Upper_mono (ok_upper_anchor A t) hu⟩

lemma ok_Lower_run {A : Arena} {X Y : Type} {t : ℝ} {x : A X} (hx : Lower t x) (e : X ≃ Y) :
    Lower t (run e x) := by
  intro Z _ _ f
  apply (free (hx (fun p => f (e p)))).via
  · route_wires
  · intro
    simp

lemma ok_Upper_run {A : Arena} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : ℝ} {x : A X} (hx : Upper t x) (e : X ≃+ Y) :
    Upper t (run e.toEquiv x) := by
  intro Z _ f
  apply (free (hx (fun p => e.symm (f p)))).via
  · route_wires
  · intro
    simp

lemma ok_Caps_run {A : Arena} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {l u : ℝ} {x : A X} (hx : Caps l u x) (e : X ≃+ Y) :
    Caps l u (run e.toEquiv x) :=
  ⟨hx.ordered, ok_Lower_run hx.lower e.toEquiv, ok_Upper_run hx.upper e⟩

/-! ## Closure -/

lemma ok_isClosed_lower {A : Arena} {X : Type} (t : ℝ) :
    IsClosed {x : A X | Lower t x} :=
  stableLower.closed.preimage
    (continuous_const (y := t) |>.prodMk (continuous_id (X := A X)))

lemma ok_isClosed_upper {A : Arena} {X : Type} [AddCommGroup X] (t : ℝ) :
    IsClosed {x : A X | Upper t x} :=
  stableUpper.closed.preimage
    (continuous_const (y := t) |>.prodMk (continuous_id (X := A X)))

lemma ok_isClosed_caps {A : Arena} {X : Type} [AddCommGroup X] (l u : ℝ) :
    IsClosed {x : A X | Caps l u x} := by
  simp only [caps_iff, Set.ofPred_and]
  exact isClosed_const.inter ((ok_isClosed_lower _).inter (ok_isClosed_upper _))

lemma ok_Lower_chord {A : Arena} {X : Type} {v : ℝ} {x y : A X}
    (hx : Lower v x) (hy : Lower v y) (t : I) :
    Lower v (chord x y t) := by
  rw [← show (1 - (t:ℝ))*v + t*v = v by ring]
  exact stableLower.convex t hx hy

lemma ok_Upper_chord {A : Arena} {X : Type} [AddCommGroup X] {v : ℝ} {x y : A X}
    (hx : Upper v x) (hy : Upper v y) (t : I) :
    Upper v (chord x y t) := by
  rw [← show (1 - (t:ℝ))*v + t*v = v by ring]
  exact stableUpper.convex t hx hy

lemma ok_Caps_chord {A : Arena} {X : Type} [AddCommGroup X] {l u : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l u y) (t : I) :
    Caps l u (chord x y t) :=
  ⟨hx.ordered, ok_Lower_chord hx.lower hy.lower t, ok_Upper_chord hx.upper hy.upper t⟩

-- Also follows by specializing disk filling as in StableFresh.
lemma free_wCenter_pack {A : Arena} {X Y : Type} (x : C(Circle,A X)) (y : C(Circle,A Y))
    (e : Perm (X × Y)) (h : ∀ z, Free (x z ⊠ y z) e) :
    Free (wCenter x ⊠ wCenter y) e := by
  let z : C(Circle, A (X × Y)) := ⟨fun t => x t ⊠ y t, by fun_prop⟩
  rw [PreservesInterpolation.wMap_pack.map x y z (fun _ => rfl)]
  exact (PreservesInterpolation.wMap_run (R := Type) (A := X × Y) (B := X × Y) e).map z z h

lemma ok_lower_wCenter {A : Arena} {X : Type} {v : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Lower v (x z)) :
    Lower v (wCenter x) := by
  rw [← wCenter_const v, ← fill_zero, ← fill_zero]
  exact stableLower.disk (.const _ v) x hx (Metric.mem_closedBall_self zero_le_one)

lemma ok_upper_wCenter {A : Arena} {X : Type} [AddCommGroup X] {v : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Upper v (x z)) :
    Upper v (wCenter x) := by
  rw [← wCenter_const v, ← fill_zero, ← fill_zero]
  exact stableUpper.disk (.const _ v) x hx (Metric.mem_closedBall_self zero_le_one)

lemma ok_caps_wCenter {A : Arena} {X : Type} [AddCommGroup X] {l u : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Caps l u (x z)) :
    Caps l u (wCenter x) :=
  ⟨(hx 1).ordered, ok_lower_wCenter x (fun z => (hx z).lower),
    ok_upper_wCenter x (fun z => (hx z).upper)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Proof
