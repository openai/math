module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitRotation
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Layout
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center

/-!
# Permuting replica blocks

At a given stage (cutoff), from a list of 2^k states there,
assemble a single state k stages later (`array`).
`shuffle`: the canonical gate for permuting the blocks.
Certified on arrays (arbitrary wire systems, thus unique by
 token-test coherence) and constructed by a layout reordering.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Supply

/-- k bits, appended bit distinguishes left (0) and right (1)
summands. -/
@[implicit_reducible] def Sun : ℕ → Type
  | 0 => Unit
  | k+1 => Sun k ⊕ Sun k

instance sunFin : (k : ℕ) → Fintype (Sun k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
      letI := sunFin k
      inferInstanceAs (Fintype (Sun k ⊕ Sun k))

lemma sun_card (k) : Fintype.card (Sun k) = 2 ^ k := by
  induction k with
  | zero => exact Fintype.card_unit
  | succ k ih =>
      rw [pow_succ', two_mul, ← ih]
      exact Fintype.card_sum

variable {R : Type 1} [GateSystem R] {A B : Reel R} {m n k : ℕ}
variable {X : R → Type*} [Wires X]

/-- Place 2^k inputs on consecutive blocks via the doubling gates. -/
def array (a : A.birth ≤ m) : {k : ℕ} → (Sun k → X (A.obj m)) → X (A.obj (m+k))
  | 0, x => x ()
  | k+1, x => run (A.next (ahead a k)) (array a (k := k) (x ∘ Sum.inl) ⊠ array a (k := k) (x ∘ Sum.inr))

def sunLayout {D : Type 1} (C : R) :
    {k : ℕ} → (Sun k → D) → Layout (fun _ : D => C) (fun _ => PUnit) (ampR C k)
  | 0, f => .one (d := f ()) .unit
  | k+1, f =>
      .pair (sunLayout C (k := k) (f ∘ Sum.inl))
            (sunLayout C (k := k) (f ∘ Sum.inr))

lemma sunLayout_bag {D : Type 1} (C : R) (f : Sun k → D) :
    (sunLayout C f).bag = ∑ i, {⟨f i,.unit⟩} := by
  induction k with
  | zero =>
      exact (Fintype.sum_unique (fun i : Unit => ({⟨f i,.unit⟩} : Multiset (Σ _ : D, PUnit)))).symm
  | succ k ih =>
      rw [sunLayout, Layout.bag, ih, ih]
      exact (Fintype.sum_sum_type (fun i : Sun k ⊕ Sun k =>
        ({⟨f i,.unit⟩} : Multiset (Σ _ : D, PUnit)))).symm

/-- Decode the literal binary layout onto one register. -/
def shutter (a : A.birth ≤ m) : (k : ℕ) → ampR (A.obj m) k ⇝ A.obj (m+k)
  | 0 => idG
  | k+1 => shutter a k ⨷ shutter a k ⨟ A.next (ahead a k)

lemma array_patch {D : Type 1} (a : A.birth ≤ m) (f : Sun k → D) (x : D → X (A.obj m)) :
    array a (x ∘ f) = run (shutter a k) ((sunLayout (A.obj m) f).patch x) := by
  induction k with
  | zero => rw [shutter, run_id]; rfl
  | succ k ih => rw [array, Function.comp_assoc, Function.comp_assoc, ih, ih,
      shutter, run_seq, sunLayout, Layout.patch, run_par]

lemma sun_exists_turn (C : R) (σ : Equiv.Perm (Sun k)) :
    ∃ g, Layout.Turn (sunLayout C (k := k) ULift.up) (sunLayout C (ULift.up ∘ σ.symm)) g :=
  Layout.exists_turn (by
    rw [sunLayout_bag, sunLayout_bag]
    exact (Equiv.sum_comp σ.symm _).symm)

def shuffle (a : A.birth ≤ m) (σ : Equiv.Perm (Sun k)) :
    A.obj (m+k) ⇝ A.obj (m+k) :=
  invG (shutter a k) ⨟ (sun_exists_turn (A.obj m) σ).choose ⨟ shutter a k

lemma run_shuffle (a : A.birth ≤ m) (σ : Equiv.Perm (Sun k))
    (x : Sun k → X (A.obj m)) :
    run (shuffle a σ) (array a x) = array a (x ∘ σ.symm) := by
  change run _ (array a ((x ∘ ULift.down.{1}) ∘ ULift.up)) =
    array a ((x ∘ ULift.down.{1}) ∘ ULift.up ∘ σ.symm)
  rw [array_patch, array_patch, shuffle, run_seq, run_inv, run_seq,
    (sun_exists_turn (A.obj m) σ).choose_spec.patch_eq]

/-- Array product decoding. -/
lemma array_pack [Coherent R] (a : A.birth ≤ m) (b : B.birth ≤ m)
    (x : Sun k → X (A.obj m)) (y : Sun k → X (B.obj m)) :
    array (both a b) (fun i => x i ⊠ y i) = (array a x ⊠ array b y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [array, Function.comp_def]
      rw [ih, ih]
      change run (weaveG ⨟ _ ⨷ _) _ = _
      simp [run_seq, weaveG, wakeG]

lemma run_echo (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) (x : Sun k → X (A.obj m)) :
    run (echo a b g k) (array a x) = array b (run g ∘ x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [array]
      rw [echo, advance, run_seq, run_inv, run_seq, run_par, ih, ih]
      rfl

/- As in `Supply.Layout` uniqueness via tokens, but homogeneous arrays
(simpler than dependent layouts; no Option needed). -/
lemma array_test (a : A.birth ≤ m) {C : R} (t : Token X)
    {f g : X (A.obj (m+k)) → X C}
    (hf : ∀ D (d : X D → _), t.ctx d → t.ctx (fun x => f (d x)))
    (hg : ∀ D (d : X D → _), t.ctx d → t.ctx (fun x => g (d x)))
    (e : ∀ x, f (array a x) = g (array a x)) : ∀ x, f x = g x := by
  induction k with
  | zero => exact fun x => e (fun _ => x)
  | succ k ih =>
      let s := A.next (ahead a k)
      intro x
      rw [← run_inv' s x]
      refine t.by_pair (hf _ _ (t.run_only s)) (hg _ _ (t.run_only s)) ?_ _
      intro y z
      refine ih (f := fun v => f (run s (v ⊠ z))) (g := fun v => g (run s (v ⊠ z)))
        (fun _ _ h => hf _ _ (t.run_ctx s (t.pack_left z h)))
        (fun _ _ h => hg _ _ (t.run_ctx s (t.pack_left z h)))
        ?_ y

      intro u
      let r := array a u
      refine ih (f := fun v => f (run s (r ⊠ v))) (g := fun v => g (run s (r ⊠ v)))
        (fun _ _ h => hf _ _ (t.run_ctx s (t.pack_right r h)))
        (fun _ _ h => hg _ _ (t.run_ctx s (t.pack_right r h)))
        ?_ z
      exact fun v => e (Sum.elim u v)

variable [Coherent R]

lemma array_gate_ext (a : A.birth ≤ m) {C : R} {f g : A.obj (m+k) ⇝ C}
    (e : ∀ (Y : R → Type) [Wires Y] (x : Sun k → Y (A.obj m)),
      run f (array a x) = run g (array a x)) : f = g :=
  Coherent.ext fun Y _ t => array_test a t (fun _ _ h => t.run_ctx f h)
    (fun _ _ h => t.run_ctx g h) (e Y)

lemma shuffle_one (a : A.birth ≤ m) :
    shuffle a (k := k) 1 = idG :=
  array_gate_ext a fun _ _ _ => by rw [run_shuffle, run_id]; rfl

lemma shuffle_mul (a : A.birth ≤ m) (σ τ : Equiv.Perm (Sun k)) :
    shuffle a (σ * τ) = shuffle a τ ⨟ shuffle a σ :=
  array_gate_ext a fun _ _ _ => by rw [run_shuffle, run_seq, run_shuffle, run_shuffle]; rfl

lemma shuffle_natural (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) (σ : Equiv.Perm (Sun k)) :
    shuffle a σ ⨟ echo a b g k = echo a b g k ⨟ shuffle b σ :=
  array_gate_ext a fun _ _ _ => by
    rw [run_seq, run_seq, run_shuffle, run_echo, run_echo, run_shuffle]
    rfl

lemma shuffle_pair (a : A.birth ≤ m) (b : B.birth ≤ m)
    (σ : Equiv.Perm (Sun k)) :
    shuffle (both a b) σ = shuffle a σ ⨷ shuffle b σ := by
  let f := shuffle (both a b) σ
  let g := shuffle a σ ⨷ shuffle b σ
  apply Coherent.ext
  intro Y _ t
  refine t.by_pair (t.run_only f) (t.run_only g) ?_
  intro x y
  refine array_test (k := k) (f := fun v => run f (v ⊠ y)) (g := fun v => run g (v ⊠ y))
    a t (fun _ _ h => t.run_ctx f (t.pack_left y h))
    (fun _ _ h => t.run_ctx g (t.pack_left y h)) ?_ x
  intro u
  refine array_test (k := k) (f := fun v => run f (array a u ⊠ v))
    (g := fun v => run g (array a u ⊠ v))
    b t (fun _ _ h => t.run_ctx f (t.pack_right _ h))
    (fun _ _ h => t.run_ctx g (t.pack_right _ h)) ?_ y
  intro v
  unfold f
  rw [show g = _ ⨷ _ from rfl, run_par, run_shuffle, run_shuffle, ← array_pack a b, run_shuffle,
    ← array_pack a b]
  rfl

/-- Concatenate bits. -/
def dawn (j : ℕ) : (k : ℕ) → Sun j × Sun k ≃ Sun (j+k)
  | 0 => Equiv.prodPUnit _
  | k+1 => (Equiv.prodSumDistrib ..).trans (.sumCongr (dawn j k) (dawn j k))

def predawn (j : ℕ) (σ : Equiv.Perm (Sun k)) : Equiv.Perm (Sun (j+k)) :=
  (dawn j k).symm.trans ((Equiv.prodCongr (Equiv.refl _) σ).trans (dawn j k))

def sunset (σ : Equiv.Perm (Sun k)) : Equiv.Perm (Sun (k+1)) :=
  Equiv.sumCongr σ σ

def sunflip (k : ℕ) : Equiv.Perm (Sun (k+1)) :=
  Equiv.sumComm (Sun k) (Sun k)

omit [Coherent R] in
lemma array_dawn (a : A.birth ≤ m) (j k : ℕ) (x : Sun (j+k) → X (A.obj m)) :
    array a x =
      cast (congrArg (fun n => X (A.obj n)) (Nat.add_assoc m j k))
        (array (ahead a j) (fun t => array a (fun r => x (dawn j k (r,t))))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have go {n l} (e : n=l) (p : A.birth ≤ n) (q : A.birth ≤ l)
          (u v : X (A.obj n)) :
          run (A.next q) (cast (by rw [←e]) u ⊠ cast (by rw [←e]) v) =
            cast (by rw [←e]) (run (A.next p) (u ⊠ v)) := by cases e; rfl

      change array (k := j+k+1) a _ = _
      rw [array, ih, ih]
      exact go (Nat.add_assoc ..) (ahead (ahead a j) k) (ahead a (j+k)) ..

lemma shuffle_predawn (a : A.birth ≤ m) (j : ℕ) (σ : Equiv.Perm (Sun k)) :
    shuffle a (predawn j σ) =
      cast (congrArg (fun n => A.obj n ⇝ A.obj n) (Nat.add_assoc m j k))
        (shuffle (ahead a j) σ) := by
  apply array_gate_ext a
  intro Y _ x
  have go {n l} (e : n=l) (g : A.obj n ⇝ A.obj n) (y : Y (A.obj n)) :
      run (cast (by rw [← e]) g : A.obj l ⇝ A.obj l) (cast (by rw [← e]) y) =
        (cast (by rw [← e]) (run g y) : Y (A.obj l)) := by cases e; rfl
  rw [run_shuffle, array_dawn a j k, array_dawn a j k x, go (Nat.add_assoc ..), run_shuffle]
  apply congrArg
  apply congrArg (array _)
  ext t
  apply congrArg (array _)
  ext r
  simp [predawn]

lemma shuffle_sunset (a : A.birth ≤ m) (σ : Equiv.Perm (Sun k)) :
    shuffle a (sunset σ) =
      advance (ahead a k) (ahead a k) (shuffle a σ) := by
  apply array_gate_ext a
  intro Y _ x
  rw [run_shuffle]
  simp only [array]
  rw [advance, run_seq, run_inv, run_seq, run_par, run_shuffle, run_shuffle]
  rfl

lemma shuffle_sunflip (a : A.birth ≤ m) :
    shuffle a (sunflip k) = toggle (ahead a k) := by
  apply array_gate_ext a
  intro Y _ x
  rw [run_shuffle]
  simp only [array]
  rw [toggle, run_seq, run_inv, run_seq, run_swap]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
