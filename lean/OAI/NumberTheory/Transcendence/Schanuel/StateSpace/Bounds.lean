module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Defect
public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.LoopCost

/-!
# Control tests for lower and upper caps (§D4)
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

attribute [local instance] proveReading proveDefectLaw

section
variable {A : StateSpace} {X Y Z W : Type}

/-! ## Helpers: displacement and stability of gates -/

def toll (x : A X) (g : Perm X) : ℝ := dist (run g x) x

def Free (x : A X) (g : Perm X) : Prop := run g x = x

lemma run_trans (e : X ≃ Y) (d : Y ≃ Z) (x : A X) :
    run (e.trans d) x = run d (run e x) := run_seq e d x

lemma undo (e : X ≃ Y) (x : A X) :
    run e.symm (run e x) = x := run_inv e x

lemma undo' (e : X ≃ Y) (y : A Y) :
    run e (run e.symm y) = y := run_inv' e y

lemma free {x : A X} {g : Perm X} (h : run g x = x) : Free x g := h

lemma Free.eq {x : A X} {g : Perm X} (h : Free x g) : run g x = x := h

lemma free_toll (x : A X) (g : Perm X) : Free x g ↔ toll x g = 0 :=
  dist_eq_zero.symm

lemma free_of_le {x : A X} {g : Perm X} (h : toll x g ≤ 0) : Free x g :=
  (free_toll _ _).mpr (le_antisymm h dist_nonneg)

lemma toll_symm (x : A X) (g : Perm X) : toll x g.symm = toll x g := by
  unfold toll
  rw [← dist_run g (run _ _) x, undo', dist_comm]

lemma toll_trans (x : A X) (g h : Perm X) :
    toll x (g.trans h) ≤ toll x g + toll x h := by
  unfold toll
  rw [run_trans, ← dist_run h (run g _) x]
  exact dist_triangle ..

lemma run_target {x : A X} {y : A Y} {e : X ≃ Y} (he : run e x = y)
    (g : X ≃ Z) (h : Y ≃ Z) (k : ∀ p, g p = h (e p)) : run g x = run h y := by
  have : g = e.trans h := Equiv.ext k
  rw [this, run_trans, he]

lemma run_conjugate {x : A X} {y : A Y} {e : X ≃ Y} {g : X ≃ Z} {h : Y ≃ W}
    {d : Z ≃ W} (he : run e x = y) (k : ∀ p, d (g p) = h (e p)) :
    run d (run g x) = run h y := by
  rw [← run_trans]
  exact run_target he (g.trans d) h k

lemma toll_via {x : A X} {y : A Y} {g : Perm X} {h : Perm Y} {e : X ≃ Y}
    (he : run e x = y) (k : ∀ p, e (g p) = h (e p)) : toll x g = toll y h := by
  unfold toll
  rw [← dist_run e (run g _) x, run_conjugate he k, he]

lemma toll_pad (x : A X) (g : Perm X) (y : A Y) :
    toll (x ⊠ y) (prodCongr g (Equiv.refl Y)) = toll x g := by
  have : run (prodCongr g (Equiv.refl Y)) (x ⊠ y) = run g x ⊠ y := by
    state_circuit
    exact Equiv.ext fun _ => rfl
  unfold toll
  rw [this, dist_pack_right]

lemma run_prod (e : X ≃ Z) (d : Y ≃ W) (x : A X) (y : A Y) :
    run (prodCongr e d) (x ⊠ y) = run e x ⊠ run d y := by
  state_circuit
  exact Equiv.ext fun _ => rfl

namespace Free

variable {x : A X} {g : Perm X}

lemma inv (h : Free x g) : Free x g.symm := by
  rw [free_toll, toll_symm, ← free_toll]
  exact h

lemma trans (h : Free x g) {f : Perm X} (hf : Free x f) : Free x (g.trans f) := by
  rw [Free, run_trans, h.eq, hf.eq]

lemma via {y : A Y} {d : Perm Y} (hy : Free y d)
    {e : X ≃ Y} (he : run e x = y) (k : ∀ p, e (g p) = d (e p)) : Free x g := by
  rw [free_toll, toll_via he k, ← free_toll]
  exact hy

lemma same {f : Perm X} (hf : Free x f) (k : ∀ p, g p = f p) : Free x g := by
  rw [Equiv.ext k]
  exact hf

lemma pad (h : Free x g) (y : A Y) : Free (x ⊠ y) (prodCongr g (Equiv.refl Y)) := by
  rw [free_toll, toll_pad, ← free_toll]
  exact h

lemma unpad (y : A Y) (h : Free (x ⊠ y) (prodCongr g (Equiv.refl Y))) : Free x g := by
  rw [free_toll, toll_pad, ← free_toll] at h
  exact h

lemma pack (h : Free x g) {y : A Y} {d : Perm Y} (hy : Free y d) :
    Free (x ⊠ y) (prodCongr g d) :=
  (run_prod g d x y).trans (by rw [h.eq, hy.eq])

end Free

/-! ## The commutator trick -/

/-- The auxiliary label $Y$ (on state $y$) allows an echo:
if the original state $x$ can translate $Y$ by a function $f$ of its label,
and $Y$ controls an action $b$ preserving $f$, then we can apply the action
with parameter $f$. -/
lemma echo [AddCommGroup Y] {x : A X} (y : A Y) (f : X → Y) (b : Y → Perm X)
    (hf : Free (x ⊠ y) (shear f)) (hb : Free (y ⊠ x) (byKey b))
    (add : ∀ u v p, b (u+v) p = b u (b v p))
    (stable : ∀ u p, f (b u p) = f p)
    {g : Perm X} (k : ∀ p, g p = b (f p) p) :
    Free x g := by
  let d := prodComm X Y
  have h : Free (x ⊠ y) (d.trans ((byKey b).trans d.symm)) := by
    apply hb.via
    · route_state
    · intro; rfl
  apply Free.unpad y
  apply (hf.inv.trans (h.trans (hf.trans h.inv))).same
  rintro ⟨p,q⟩
  simp [d, stable, k, add]

lemma relay [AddCommGroup Y] {x : A X} {y : A Y} (z : A Y) (f : X → Y)
    (send : Free (x ⊠ z) (shear f))
    (receive : Free (z ⊠ y) (shear id)) :
    Free (x ⊠ y) (shear f) := by
  apply echo z (fun p => f p.1) (fun u => prodCongr (Equiv.refl _) (Equiv.subRight u))
  · apply (send.pad y).via
    · route_state
    · intro; rfl
  · apply (receive.pad x).via
    · route_state
    · intro; rfl
  · simp [sub_sub, add_comm]
  · intros; rfl
  · intro; rfl

lemma from_lower [AddCommGroup Y] [Alphabet Y] {l : ℝ} {x : A X} (h : Lower l x)
    (f : X → Y) : Free (x ⊠ A.anchor Y l) (shear f) := h _

end

lemma ok_fix_shear {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper l y) :
    run (shear f) (x ⊠ y) = x ⊠ y := by
  have := A.alphabet y
  exact relay (A.anchor Y l) f (from_lower hx f) (hy id)

/-! ## One-gate tests -/

lemma ok_lower_anchor (A : StateSpace) {X : Type} [Alphabet X] (t : ℝ) :
    Lower t (A.anchor X t) := by
  intro Y _ f
  rw [← anchor_prod, run_anchor]

lemma ok_upper_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X] (t : ℝ) :
    Upper t (A.anchor X t) := by
  intro Y _ f
  rw [← anchor_prod, run_anchor]

lemma ok_upper_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (u : ℝ) (x : A X) :
    Upper u x ↔ run (shear id) (A.anchor X u ⊠ x) = A.anchor X u ⊠ x := by
  refine ⟨fun h => h id, ?_⟩
  intro h Y _ f
  exact relay _ f (ok_upper_anchor A u f) h

/-- Cost to control permutations of fresh anchors.
The lookup lemma (`DigitPhase.LoopCost.read_bill`) is a reusable circuit construction
we apply to this cost. -/
def costs {A : StateSpace} {X : Type} (x : A X) (l : ℝ) : DigitPhase.LoopCost X where
  bill {Y} _ f := toll (x ⊠ A.anchor Y l) (byKey f)
  free {Y} _ g := by
    apply le_of_eq
    rw [← free_toll]
    have h : Free (A.anchor Y l) g := A.run_anchor g l
    apply (h.pad x).via
    · route_state
    · intro; rfl
  mul_le f g := by
    rw [show byKey (f*g) = (byKey g).trans (byKey f) from Equiv.ext fun _ => rfl, add_comm]
    apply toll_trans
  inv_le f := by
    rw [show byKey f⁻¹ = (byKey f).symm from Equiv.ext fun _ => rfl, toll_symm]
  pad {Y Z V} _ _ _ f g e h := by
    rw [← A.run_anchor e.symm l, A.anchor_prod, ← toll_pad (x ⊠ A.anchor Y l) _ (A.anchor Z l)]
    apply toll_via
    · route_state
    · intro p
      simp [h]

lemma ok_lower_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (l : ℝ) (x : A X) :
    Lower l x ↔ run (shear id) (x ⊠ A.anchor X l) = x ⊠ A.anchor X l := by
  refine ⟨fun h => from_lower h id, ?_⟩
  intro h Y _ f
  have ht := (costs x l).read_bill f id
  have ha : Free (x ⊠ A.anchor X l) (byKey fun p => Equiv.addRight p) := by
    apply (free h).inv.same
    intro
    rfl
  apply free_of_le
  refine ht.trans ?_
  unfold costs
  rw [free_toll] at ha
  simp [ha]

open scoped Alphabet in
@[implicit_reducible] def groupFor (X : Type) [Alphabet X] : AddCommGroup X := by
  letI := Fintype.ofFinite X
  exact (Fintype.equivFin X).addCommGroup

/-! ## Tensor products -/

section
variable {A : StateSpace} {X Y Z W : Type}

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

lemma ok_lower_pack {A : StateSpace} {X Y : Type} (l : ℝ) (x : A X) (y : A Y) :
    Lower l (x ⊠ y) ↔ Lower l x ∧ Lower l y := by
  have := A.alphabet x
  have := A.alphabet y
  let := groupFor X
  let := groupFor Y
  rw [ok_lower_iff, ok_lower_iff, ok_lower_iff, anchor_prod, shear_id_pack]

lemma ok_upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (t : ℝ) (x : A X) (y : A Y) :
    Upper t (x ⊠ y) ↔ Upper t x ∧ Upper t y := by
  have := A.alphabet x
  have := A.alphabet y
  rw [ok_upper_iff, ok_upper_iff, ok_upper_iff, anchor_prod, shear_id_pack]

lemma caps_iff {A : StateSpace} {X : Type} [AddCommGroup X] (x : A X) (l u : ℝ) :
    Caps l u x ↔ l ≤ u ∧ Lower l x ∧ Upper u x :=
  ⟨fun h => ⟨h.ordered, h.lower, h.upper⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma ok_caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (l u : ℝ) (x : A X) (y : A Y) :
    Caps l u (x ⊠ y) ↔ Caps l u x ∧ Caps l u y := by
  rw [caps_iff, caps_iff, caps_iff, ok_lower_pack, ok_upper_pack]
  tauto

lemma ok_Lower_pack {A : StateSpace} {X Y : Type}
    {t : ℝ} {x : A X} {y : A Y} (hx : Lower t x) (hy : Lower t y) :
    Lower t (x ⊠ y) :=
  (ok_lower_pack ..).mpr ⟨hx,hy⟩

lemma ok_Upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : ℝ} {x : A X} {y : A Y} (hx : Upper t x) (hy : Upper t y) :
    Upper t (x ⊠ y) :=
  (ok_upper_pack ..).mpr ⟨hx,hy⟩

lemma ok_Caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {l u : ℝ} {x : A X} {y : A Y} (hx : Caps l u x) (hy : Caps l u y) :
    Caps l u (x ⊠ y) :=
  (ok_caps_pack ..).mpr ⟨hx,hy⟩

/-! ## Waves: asymptotic flow towards readings -/

section

variable {A : StateSpace} {X Y Z W : Type}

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

lemma Free.wave {x : A X} {e : Perm X} (h : Free x e) (f : X → Y) (s : ℝ≥0)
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

lemma ok_lower_read (A : StateSpace) {X Y : Type} [Alphabet X] (f : X → Y) {t : ℝ} (ht : 0 ≤ t) :
    Lower 0 (A.read f t) := by
  intro Z _ g
  let s : ℝ≥0 := ⟨t,ht⟩
  have : wave f s (A.anchor X 0) = A.read f t := by
    simpa [wave_eq] using! (A.readRay f).flow_ray 0 s
  rw [← this, ← wave_left]
  apply (free (ok_lower_anchor A 0 g)).wave _ _ (Equiv.refl Y)
  intro; rfl

lemma ok_Lower_shift {A : StateSpace} {X : Type} {t : ℝ} {x : A X} (hx : Lower t x) (s : ℝ) :
    Lower (t+s) (A.shift x s) := by
  intro Y _ f
  rw [← shift_anchor, ← shift_pack]
  exact (free_shift ..).mpr (hx f)

lemma ok_Upper_shift {A : StateSpace} {X : Type} [AddCommGroup X] {t : ℝ} {x : A X} (hx : Upper t x) (s : ℝ) :
    Upper (t+s) (A.shift x s) := by
  intro Y _ f
  rw [← shift_anchor, ← shift_pack]
  exact (free_shift ..).mpr (hx f)

lemma ok_Caps_shift {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u : ℝ} {x : A X} (hx : Caps l u x) (s : ℝ) :
    Caps (l+s) (u+s) (A.shift x s) :=
  ⟨by linarith [hx.ordered], ok_Lower_shift hx.lower s, ok_Upper_shift hx.upper s⟩

lemma ok_Lower_mono {A : StateSpace} {X : Type} {l k : ℝ} {x : A X} (h : Lower l x) (hk : k ≤ l) :
    Lower k x := by
  intro Y _ f
  let s : ℝ≥0 := ⟨l-k, sub_nonneg.mpr hk⟩
  apply (free_shift _ _ s).mp
  rw [shift_pack, shift_anchor, show k + (s : ℝ) = l by change k + (l-k) = _; ring,
    ← wave_fst]
  exact (free (h f)).wave _ _ (Equiv.refl X) (fun _ => rfl)

lemma ok_Upper_mono {A : StateSpace} {X : Type} [AddCommGroup X]
    {u k : ℝ} {x : A X} (h : Upper u x) (hk : u ≤ k) :
    Upper k x := by
  intro Y _ f
  let s : ℝ≥0 := ⟨k-u, sub_nonneg.mpr hk⟩
  have he : k = u + (s : ℝ) := by change k = u + (k-u); ring
  rw [he, ← shift_anchor, ← wave_fst]
  exact (free (h f)).wave _ _ (Equiv.refl Y) (fun _ => rfl)

lemma ok_Caps_mono {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u l' u' : ℝ} {x : A X} (h : Caps l u x) (hl : l' ≤ l) (hu : u ≤ u') :
    Caps l' u' x :=
  ⟨hl.trans (h.ordered.trans hu), ok_Lower_mono h.lower hl, ok_Upper_mono h.upper hu⟩

lemma ok_caps_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X]
    {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Caps l u (A.anchor X t) :=
  ⟨hl.trans hu, ok_Lower_mono (ok_lower_anchor A t) hl, ok_Upper_mono (ok_upper_anchor A t) hu⟩

lemma ok_Lower_run {A : StateSpace} {X Y : Type} {t : ℝ} {x : A X} (hx : Lower t x) (e : X ≃ Y) :
    Lower t (run e x) := by
  intro Z _ f
  apply (free (hx (fun p => f (e p)))).via
  · route_state
  · intro
    simp

lemma ok_Upper_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : ℝ} {x : A X} (hx : Upper t x) (e : X ≃+ Y) :
    Upper t (run e.toEquiv x) := by
  intro Z _ f
  apply (free (hx (fun p => e.symm (f p)))).via
  · route_state
  · intro
    simp

lemma ok_Caps_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {l u : ℝ} {x : A X} (hx : Caps l u x) (e : X ≃+ Y) :
    Caps l u (run e.toEquiv x) :=
  ⟨hx.ordered, ok_Lower_run hx.lower e.toEquiv, ok_Upper_run hx.upper e⟩

/-! ## Closure -/

lemma ok_isClosed_lower {A : StateSpace} {X : Type} (t : ℝ) :
    IsClosed {x : A X | Lower t x} := by
  unfold Lower
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  have c : Continuous (fun x : A X => x ⊠ A.anchor Y t) :=
    (isometry_pack_right _).continuous
  exact isClosed_eq ((continuous_run _).comp c) c

lemma ok_isClosed_upper {A : StateSpace} {X : Type} [AddCommGroup X] (t : ℝ) :
    IsClosed {x : A X | Upper t x} := by
  unfold Upper
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  have c : Continuous (fun x : A X => A.anchor Y t ⊠ x) :=
    (isometry_pack_left _).continuous
  exact isClosed_eq ((continuous_run _).comp c) c

lemma ok_isClosed_caps {A : StateSpace} {X : Type} [AddCommGroup X] (l u : ℝ) :
    IsClosed {x : A X | Caps l u x} := by
  simp only [caps_iff, Set.ofPred_and]
  exact isClosed_const.inter ((ok_isClosed_lower _).inter (ok_isClosed_upper _))

lemma ok_Lower_chord {A : StateSpace} {X : Type} {v : ℝ} {x y : A X}
    (hx : Lower v x) (hy : Lower v y) (t : I) :
    Lower v (chord x y t) := by
  intro Y _ f
  rw [← chord_same (A.anchor Y v) t, ← chord_pack, run_chord, hx f, hy f]

lemma ok_Upper_chord {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} {x y : A X}
    (hx : Upper v x) (hy : Upper v y) (t : I) :
    Upper v (chord x y t) := by
  intro Y _ f
  rw [← chord_same (A.anchor Y v) t, ← chord_pack, run_chord, hx f, hy f]

lemma ok_Caps_chord {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l u y) (t : I) :
    Caps l u (chord x y t) :=
  ⟨hx.ordered, ok_Lower_chord hx.lower hy.lower t, ok_Upper_chord hx.upper hy.upper t⟩

lemma free_wCenter_pack {A : StateSpace} {X Y : Type} (x : C(Circle,A X)) (y : C(Circle,A Y))
    (e : Perm (X × Y)) (h : ∀ z, Free (x z ⊠ y z) e) :
    Free (wCenter x ⊠ wCenter y) e := by
  let z : C(Circle, A (X × Y)) := ⟨fun t => x t ⊠ y t, by fun_prop⟩
  rw [PreservesInterpolation.wMap_pack.map x y z (fun _ => rfl)]
  exact (PreservesInterpolation.wMap_run (R := Type) (A := X × Y) (B := X × Y) e).map z z h

lemma ok_lower_wCenter {A : StateSpace} {X : Type} {v : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Lower v (x z)) :
    Lower v (wCenter x) := by
  intro Y _ f
  rw [← wCenter_const (A.anchor Y v)]
  exact free_wCenter_pack _ _ _ (fun z => hx z f)

lemma ok_upper_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Upper v (x z)) :
    Upper v (wCenter x) := by
  intro Y _ f
  rw [← wCenter_const (A.anchor Y v)]
  exact free_wCenter_pack _ _ _ (fun z => hx z f)

lemma ok_caps_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Caps l u (x z)) :
    Caps l u (wCenter x) :=
  ⟨(hx 1).ordered, ok_lower_wCenter x (fun z => (hx z).lower),
    ok_upper_wCenter x (fun z => (hx z).upper)⟩

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
