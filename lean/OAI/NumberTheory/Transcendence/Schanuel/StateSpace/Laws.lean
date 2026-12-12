module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Chart

/-!
# Finite wire calculus (§D2-6)

Coordinates are **labels**; the shear action used in defect is minus. $D(y,x)$ is the
defect from x to y, first argument target. Hence this vanishes when x dominates y.

Theorems on the interface below use an instance [StateSpace.Facts], supplied as assembly step.
Individual classes (if imported in a signature) are implied by this one. Names are
available by opening StateSpace.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter Topology
open scoped unitInterval NNReal

namespace StateSpace

/-! ## Entropy and readings -/

section

variable {A : StateSpace} {X Y : Type}

/-- Entropy $h_x(f)$ is the Busemann function for reading $f$.
Its sign is opposite to length in the case of total reading. -/
def entropy (x : A X) (f : X → Y) : ℝ :=
  letI := A.alphabet x
  (A.readRay f).bus x

end

class Reading : Prop where
  entropy_congr {A : StateSpace} {X Y Z : Type} (x : A X) {f : X → Y} {g : X → Z}
      (h : Refines f g) (h' : Refines g f) :
      entropy x f = entropy x g
  entropy_id {A : StateSpace} {X : Type} (x : A X) :
      entropy x id = - A.length x
  entropy_const {A : StateSpace} {X Y : Type} (x : A X) (c : Y) :
      entropy x (fun _ => c) = 0
  entropy_anchor (A : StateSpace) {X Y : Type} [Alphabet X] (s : ℝ) (f : X → Y) :
      entropy (A.anchor X s) f = -s * shannon f
  lipschitz_entropy {A : StateSpace} {X Y : Type} [Alphabet X] (f : X → Y) :
      LipschitzWith ⟨√(shannon f), Real.sqrt_nonneg _⟩ (fun x : A X => entropy x f)
  continuous_entropy {A : StateSpace} {X Y : Type} (f : X → Y) :
      Continuous (fun x : A X => entropy x f)
  entropy_shift {A : StateSpace} {X Y : Type} [Alphabet X] (x : A X) (s : ℝ) (f : X → Y) :
      entropy (A.shift x s) f = entropy x f - s * shannon f
  entropy_chord {A : StateSpace} {X Y : Type} (x y : A X) (t : I) (f : X → Y) :
      entropy (chord x y t) f ≤ (1 - t : ℝ) * entropy x f + t * entropy y f
  entropy_wCenter {A : StateSpace} {X Y : Type} (x : C(Circle,A X)) (f : X → Y) :
      entropy (wCenter x) f ≤ ∫ z, entropy (x z) f ∂circleMeasure
  entropy_pack {A : StateSpace} {X Y Z W : Type} (x : A X) (y : A Y) (f : X → Z) (g : Y → W) :
      entropy (x ⊠ y) (Prod.map f g) = entropy x f + entropy y g
  entropy_pack_left {A : StateSpace} {X Y Z : Type} (x : A X) (y : A Y) (f : X → Z) :
      entropy (x ⊠ y) (fun p => f p.1) = entropy x f
  entropy_pack_right {A : StateSpace} {X Y Z : Type} (x : A X) (y : A Y) (f : Y → Z) :
      entropy (x ⊠ y) (fun p => f p.2) = entropy y f
  entropy_run {A : StateSpace} {X Y Z : Type} (e : X ≃ Y) (x : A X) (f : Y → Z) :
      entropy (run e x) f = entropy x (fun z => f (e z))
  entropy_refines_lip {A : StateSpace} {X Y Z : Type} [Alphabet X]
      {f : X → Y} {g : X → Z} (h : Refines f g) (x y : A X) :
      entropy x f - entropy x g ≤ entropy y f - entropy y g +
      √(shannon f - shannon g) * dist x y
  entropy_pair_le {A : StateSpace} {X Y Z W : Type} (x : A X) (e : X ≃ (Y × Z) × W) :
      entropy x (fun p => (e p).1) ≤
      entropy x (fun p => (e p).1.1) + entropy x (fun p => (e p).1.2)
  entropy_total_le {A : StateSpace} {X Y Z W : Type} (x : A X) (e : X ≃ (Y × Z) × W) :
      entropy x (fun p => (e p).2) - A.length x ≤
      entropy x (fun p => ((e p).1.1, (e p).2)) +
        entropy x (fun p => ((e p).1.2, (e p).2))
  entropy_axes {A : StateSpace} {X Q K : Type} (x : A X) (e : X ≃ Q × K) :
      - A.length x ≤ entropy x (fun p => (e p).1) + entropy x (fun p => (e p).2)
  dist_shift_left {A : StateSpace} {X Y : Type}
      (z : A (X × Y)) (x : A X) (y : A Y) {s : ℝ} (hs : 0 ≤ s) :
      dist z (A.shift x s ⊠ y) ^ 2 ≤ dist z (x ⊠ y) ^ 2 +
      2 * s * (entropy z Prod.fst + A.length x) + s ^ 2 * width X
  dist_shift_right {A : StateSpace} {X Y : Type}
      (z : A (X × Y)) (x : A X) (y : A Y) {s : ℝ} (hs : 0 ≤ s) :
      dist z (x ⊠ A.shift y s) ^ 2 ≤ dist z (x ⊠ y) ^ 2 +
      2 * s * (entropy z Prod.snd + A.length y) + s ^ 2 * width Y

export Reading (
  entropy_congr entropy_id entropy_const entropy_anchor lipschitz_entropy continuous_entropy
  entropy_shift entropy_chord entropy_wCenter entropy_pack entropy_pack_left entropy_pack_right
  entropy_run entropy_refines_lip entropy_pair_le entropy_total_le entropy_axes dist_shift_left
  dist_shift_right)

/-! ## Shear defects -/

section

variable {A : StateSpace} {X Y : Type} [AddCommGroup Y]

/-- Defect: by the entropy of the sheared reading. -/
def defect (f : X → Y) (x : A X) (y : A Y) : ℝ :=
  entropy (x ⊠ y) (fun p => p.2 - f p.1) + A.length y

/-- Identity defect; argument order **target**, then **source**. -/
def D (target source : A Y) : ℝ := defect id source target

/-- Distance moved by shear (un-squared). -/
def displacement (f : X → Y) (x : A X) (y : A Y) : ℝ :=
  dist (run (shear f) (x ⊠ y)) (x ⊠ y)

end

class DefectLaw : Prop where
  defect_nonneg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
      0 ≤ defect f x y
  defect_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (x : A X) (y : A Y) :
      defect (fun _ => 0) x y = 0
  defect_eq_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y)
      (h : run (shear f) (x ⊠ y) = x ⊠ y) :
      defect f x y = 0
  defect_shift {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) (s : ℝ) :
      defect f (A.shift x s) (A.shift y s) = defect f x y
  D_sub {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
      D x y - D y x = A.length x - A.length y
  continuous_defect {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) :
      Continuous (fun p : A X × A Y => defect f p.1 p.2)
  defect_chord {A : StateSpace} {X Y : Type} [AddCommGroup Y]
      (f : X → Y) (x x' : A X) (y y' : A Y) (t : I) :
      defect f (chord x x' t) (chord y y' t) ≤
      (1 - t : ℝ) * defect f x y + t * defect f x' y'
  defect_wCenter {A : StateSpace} {X Y : Type} [AddCommGroup Y]
      (f : X → Y) (x : C(Circle,A X)) (y : C(Circle,A Y)) :
      defect f (wCenter x) (wCenter y) ≤ ∫ z, defect f (x z) (y z) ∂circleMeasure
  defect_run {A : StateSpace} {X Y Z : Type} [AddCommGroup Y]
      (e : X ≃ Z) (x : A X) (y : A Y) (f : Z → Y) :
      defect f (run e x) y = defect (fun p => f (e p)) x y
  defect_run_target {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
      (e : Y ≃+ Z) (x : A X) (y : A Y) (f : X → Z) :
      defect f x (run e.toEquiv y) = defect (fun p => e.symm (f p)) x y
  defect_pack {A : StateSpace} {X Y Z W : Type} [AddCommGroup Z] [AddCommGroup W]
      (f : X → Z) (g : Y → W) (x : A X) (y : A Y) (z : A Z) (w : A W) :
      defect (Prod.map f g) (x ⊠ y) (z ⊠ w) = defect f x z + defect g y w
  defect_pack_src {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
      (f : X → Z) (x : A X) (y : A Y) (z : A Z) :
      defect (fun p => f p.1) (x ⊠ y) z = defect f x z
  defect_pack_tgt {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
      (f : X → Y) (x : A X) (y : A Y) (z : A Z) :
      defect (fun p => (f p, 0)) x (y ⊠ z) = defect f x y
  defect_row {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
      (f : X → Z) (g : Y → Z) (x : A X) (y : A Y) (z : A Z) :
      defect (fun p => f p.1 + g p.2) (x ⊠ y) z ≤ defect f x z + defect g y z
  defect_col {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
      (f : X → Y) (g : X → Z) (x : A X) (y : A Y) (z : A Z) :
      defect (fun p => (f p,g p)) x (y ⊠ z) ≤ defect f x y + defect g x z
  entropy_key {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
      (x : A X) (y : A Y) (e : X ≃ Q × K) (f : X → Y) (g : Y → Equiv.Perm Q) :
      entropy x (fun p => (e p).1) ≤
      entropy (x ⊠ y) (fun p => g (p.2 - f p.1) (e p.1).1) + defect f x y
  defect_triangle {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
      (f : X → Y) (g : Y → Z) (h : X → Z)
      (x : A X) (y : A Y) (z : A Z) :
      defect h x z ≤ defect f x y +
      defect (fun p => h p.1 + g (p.2 - f p.1)) (x ⊠ y) z
  defect_comp {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
      (f : X → Y) (g : Y →+ Z) (x : A X) (y : A Y) (z : A Z) :
      defect (fun p => g (f p)) x z ≤ defect f x y + defect g y z
  defect_add {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f g : X → Y) (x : A X) (y z : A Y) :
      defect (fun p => f p + g p) x y ≤ defect f x y + defect g x z + D y z

export DefectLaw (
  defect_nonneg defect_zero defect_eq_zero defect_shift D_sub continuous_defect defect_chord
  defect_wCenter defect_run defect_run_target defect_pack defect_pack_src defect_pack_tgt
  defect_row defect_col entropy_key defect_triangle defect_comp defect_add)

/-! ## Caps and shear test -/

section

variable {A : StateSpace} {X : Type}

/-- Lower cap $l$: controls arbitrary permutations of fresh labels at temperature $l$. -/
def Lower (l : ℝ) (x : A X) : Prop :=
  ∀ {Y : Type} [Alphabet Y] (f : X → Equiv.Perm Y),
    run (byKey f) (x ⊠ A.anchor Y l) = x ⊠ A.anchor Y l

variable [AddCommGroup X]

/-- Upper cap $u$: allows translations controlled by fresh labels at temperature $u$. -/
def Upper (u : ℝ) (x : A X) : Prop :=
  ∀ {Y : Type} [Alphabet Y] (f : Y → X),
    run (shear f) (A.anchor Y u ⊠ x) = A.anchor Y u ⊠ x

structure Caps (l u : ℝ) (x : A X) : Prop where
  ordered : l ≤ u
  lower : Lower l x
  upper : Upper u x

end

class ControlLaw : Prop where
  Lower_mono {A : StateSpace} {X : Type} {l k : ℝ} {x : A X} (h : Lower l x) (hk : k ≤ l) :
      Lower k x
  Upper_mono {A : StateSpace} {X : Type} [AddCommGroup X]
      {u k : ℝ} {x : A X} (h : Upper u x) (hk : u ≤ k) :
      Upper k x
  Caps_mono {A : StateSpace} {X : Type} [AddCommGroup X]
      {l u l' u' : ℝ} {x : A X} (h : Caps l u x) (hl : l' ≤ l) (hu : u ≤ u') :
      Caps l' u' x
  lower_pack {A : StateSpace} {X Y : Type} (l : ℝ) (x : A X) (y : A Y) :
      Lower l (x ⊠ y) ↔ Lower l x ∧ Lower l y
  isClosed_lower {A : StateSpace} {X : Type} (t : ℝ) :
      IsClosed {x : A X | Lower t x}
  Lower_pack {A : StateSpace} {X Y : Type}
      {t : ℝ} {x : A X} {y : A Y} (hx : Lower t x) (hy : Lower t y) :
      Lower t (x ⊠ y)
  Lower_run {A : StateSpace} {X Y : Type} {t : ℝ} {x : A X} (hx : Lower t x) (e : X ≃ Y) :
      Lower t (run e x)
  Lower_shift {A : StateSpace} {X : Type} {t : ℝ} {x : A X} (hx : Lower t x) (s : ℝ) :
      Lower (t+s) (A.shift x s)
  upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      (t : ℝ) (x : A X) (y : A Y) :
      Upper t (x ⊠ y) ↔ Upper t x ∧ Upper t y
  isClosed_upper {A : StateSpace} {X : Type} [AddCommGroup X] (t : ℝ) :
      IsClosed {x : A X | Upper t x}
  Upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      {t : ℝ} {x : A X} {y : A Y} (hx : Upper t x) (hy : Upper t y) :
      Upper t (x ⊠ y)
  Upper_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      {t : ℝ} {x : A X} (hx : Upper t x) (e : X ≃+ Y) :
      Upper t (run e.toEquiv x)
  Upper_shift {A : StateSpace} {X : Type} [AddCommGroup X] {t : ℝ} {x : A X} (hx : Upper t x) (s : ℝ) :
      Upper (t+s) (A.shift x s)
  caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      (l u : ℝ) (x : A X) (y : A Y) :
      Caps l u (x ⊠ y) ↔ Caps l u x ∧ Caps l u y
  isClosed_caps {A : StateSpace} {X : Type} [AddCommGroup X] (l u : ℝ) :
      IsClosed {x : A X | Caps l u x}
  Caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      {l u : ℝ} {x : A X} {y : A Y} (hx : Caps l u x) (hy : Caps l u y) :
      Caps l u (x ⊠ y)
  Caps_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      {l u : ℝ} {x : A X} (hx : Caps l u x) (e : X ≃+ Y) :
      Caps l u (run e.toEquiv x)
  Caps_shift {A : StateSpace} {X : Type} [AddCommGroup X]
      {l u : ℝ} {x : A X} (hx : Caps l u x) (s : ℝ) :
      Caps (l+s) (u+s) (A.shift x s)
  Lower_chord {A : StateSpace} {X : Type} {v : ℝ} {x y : A X}
      (hx : Lower v x) (hy : Lower v y) (t : I) :
      Lower v (chord x y t)
  lower_wCenter {A : StateSpace} {X : Type} {v : ℝ} (x : C(Circle,A X))
      (hx : ∀ z, Lower v (x z)) :
      Lower v (wCenter x)
  Upper_chord {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} {x y : A X}
      (hx : Upper v x) (hy : Upper v y) (t : I) :
      Upper v (chord x y t)
  upper_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} (x : C(Circle,A X))
      (hx : ∀ z, Upper v (x z)) :
      Upper v (wCenter x)
  Caps_chord {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} {x y : A X}
      (hx : Caps l u x) (hy : Caps l u y) (t : I) :
      Caps l u (chord x y t)
  caps_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} (x : C(Circle,A X))
      (hx : ∀ z, Caps l u (x z)) :
      Caps l u (wCenter x)
  lower_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (l : ℝ) (x : A X) :
      Lower l x ↔ run (shear id) (x ⊠ A.anchor X l) = x ⊠ A.anchor X l
  upper_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (u : ℝ) (x : A X) :
      Upper u x ↔ run (shear id) (A.anchor X u ⊠ x) = A.anchor X u ⊠ x
  lower_anchor (A : StateSpace) {X : Type} [Alphabet X] (t : ℝ) :
      Lower t (A.anchor X t)
  upper_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X] (t : ℝ) :
      Upper t (A.anchor X t)
  caps_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X]
      {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
      Caps l u (A.anchor X t)
  lower_read (A : StateSpace) {X Y : Type} [Alphabet X] (f : X → Y) {t : ℝ} (ht : 0 ≤ t) :
      Lower 0 (A.read f t)
  Lower_le_length {A : StateSpace} {X : Type} {l : ℝ} {x : A X} (h : Lower l x) :
      l * width X ≤ A.length x
  Upper_length_le {A : StateSpace} {X : Type} [AddCommGroup X] {u : ℝ} {x : A X} (h : Upper u x) :
      A.length x ≤ u * width X
  displacement_sq_le {A : StateSpace} {X Y : Type} [AddCommGroup Y]
      (f : X → Y) {l u : ℝ} {x : A X} {y : A Y}
      (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
      displacement f x y ^ 2 ≤ 2 * (u-l) * defect f x y
  fix_shear {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
      (hx : Lower l x) (hy : Upper l y) :
      run (shear f) (x ⊠ y) = x ⊠ y
  defect_eq_zero_of_caps {A : StateSpace} {X Y : Type} [AddCommGroup Y]
      (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
      (hx : Lower l x) (hy : Upper l y) :
      defect f x y = 0
  defect_le {A : StateSpace} {X Y : Type} [Alphabet X] [AddCommGroup Y]
      (f : X → Y) {l u : ℝ} {x : A X} {y : A Y}
      (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
      defect f x y ≤ 8 * (u-l) * shannon f
  defect_le_perturb {A : StateSpace} {X Y : Type} [Alphabet X] [AddCommGroup Y]
      (f g : X → Y) {l u : ℝ} {x : A X} {y : A Y}
      (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
      defect f x y ≤ defect g x y + 8 * (u-l) * shannon (fun p => f p - g p)
  D_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X] (t s : ℝ) :
      D (A.anchor X t) (A.anchor X s) = width X * max (t-s) 0
  Caps_eq_anchor {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
      {l : ℝ} {x : A X} (h : Caps l l x) :
      x = A.anchor X l
  entropy_le_perturb {A : StateSpace} {X K Y : Type} [Alphabet X] [AddCommGroup Y] [Alphabet Y]
      (e : X × Y ≃ Y × K) (f : X → Y)
      {l u : ℝ} {x : A X} {y : A Y} (hx : Lower l x) (hy : Caps l u y) :
      entropy (x ⊠ y) (fun p => (e p).1) ≤
      entropy (x ⊠ y) (fun p => p.2 - f p.1) +
        8 * (u-l) * shannon (fun p => (e p).1 - (p.2 - f p.1))
  dist_le_displacement {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
      dist x y ≤ 2 * displacement id x y + displacement id y x
  Caps_dist_lower {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
      {x : A X} {l u : ℝ} (hx : Caps l u x) :
      dist x (A.anchor X l) ^ 2 ≤ (u-l) * (A.length x - l * width X)
  Caps_dist_upper {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
      {x : A X} {l u : ℝ} (hx : Caps l u x) :
      dist x (A.anchor X u) ^ 2 ≤ (u-l) * (u * width X - A.length x)
  displacement_neg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
      displacement (fun p => - f p) x y = displacement f x y

export ControlLaw (
  lower_pack isClosed_lower upper_pack isClosed_upper caps_pack isClosed_caps lower_wCenter
  upper_wCenter caps_wCenter lower_iff upper_iff lower_anchor upper_anchor caps_anchor
  lower_read displacement_sq_le fix_shear defect_eq_zero_of_caps defect_le defect_le_perturb
  D_anchor entropy_le_perturb dist_le_displacement displacement_neg)

alias Lower.mono := ControlLaw.Lower_mono
alias Upper.mono := ControlLaw.Upper_mono
alias Caps.mono := ControlLaw.Caps_mono
alias Lower.pack := ControlLaw.Lower_pack
alias Lower.run := ControlLaw.Lower_run
alias Lower.shift := ControlLaw.Lower_shift
alias Upper.pack := ControlLaw.Upper_pack
alias Upper.run := ControlLaw.Upper_run
alias Upper.shift := ControlLaw.Upper_shift
alias Caps.pack := ControlLaw.Caps_pack
alias Caps.run := ControlLaw.Caps_run
alias Caps.shift := ControlLaw.Caps_shift
alias Lower.chord := ControlLaw.Lower_chord
alias Upper.chord := ControlLaw.Upper_chord
alias Caps.chord := ControlLaw.Caps_chord
alias Lower.le_length := ControlLaw.Lower_le_length
alias Upper.length_le := ControlLaw.Upper_length_le
alias Caps.eq_anchor := ControlLaw.Caps_eq_anchor
alias Caps.dist_lower := ControlLaw.Caps_dist_lower
alias Caps.dist_upper := ControlLaw.Caps_dist_upper

/-! ## Splitting -/

section
variable {A : StateSpace} {Q K : Type}

/-- Both sides of a register split are themselves registers. -/
lemma alphabets (x : A (Q × K)) : Alphabet Q ∧ Alphabet K :=
  letI := A.alphabet x
  ⟨Alphabet.of_dvd (Y := Q × K) (by rw [Nat.card_prod]; exact dvd_mul_right ..),
   Alphabet.of_dvd (Y := Q × K) (by rw [Nat.card_prod]; exact dvd_mul_left ..)⟩

/-- Components of the projection onto products. -/
def splitPair (x : A (Q × K)) : A Q × A K := by
  classical
  letI := (alphabets x).1
  letI := (alphabets x).2
  exact if h : ∃ p : A Q × A K, ∀ (q : A Q) (k : A K),
      dist x (p.1 ⊠ p.2) ≤ dist x (q ⊠ k)
    then h.choose else (A.anchor Q 0, A.anchor K 0)

def splitQ (x : A (Q × K)) : A Q := (splitPair x).1

def splitK (x : A (Q × K)) : A K := (splitPair x).2

def splitState (x : A (Q × K)) : A (Q × K) :=
  splitQ x ⊠ splitK x

end

class SplitLaw : Prop where
  split_proj {A : StateSpace} {Q K : Type} (x : A (Q × K)) (q : A Q) (k : A K) :
      dist x (splitState x) ^ 2 + dist (splitState x) (q ⊠ k) ^ 2 ≤ dist x (q ⊠ k) ^ 2
  dist_split {A : StateSpace} {Q K : Type} (x y : A (Q × K)) :
      dist (splitState x) (splitState y) ≤ dist x y
  split_pack {A : StateSpace} {Q K : Type} (q : A Q) (k : A K) :
      splitState (q ⊠ k) = q ⊠ k
  split_length {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
      A.length (splitState x) = A.length x
  split_shift {A : StateSpace} {Q K : Type} (x : A (Q × K)) (t : ℝ) :
      splitState (A.shift x t) = A.shift (splitState x) t
  split_run {A : StateSpace} {Q K R L : Type} (x : A (Q × K)) (e : Q ≃ R) (d : K ≃ L) :
      splitState (run (e.prodCongr d) x) = run (e.prodCongr d) (splitState x)
  split_tensor {A : StateSpace} {Q K R L : Type} (x : A (Q × K)) (y : A (R × L)) :
      splitState (run (Equiv.prodProdProdComm ..) (x ⊠ y)) =
      run (Equiv.prodProdProdComm ..) (splitState x ⊠ splitState y)
  split_swap {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
      splitState (run (Equiv.prodComm ..) x) = run (Equiv.prodComm ..) (splitState x)
  split_preserves {A : StateSpace} {Q K : Type}
      {s : Set (A (Q × K))} (hc : IsClosed s) (hg : Geoconvex s)
      (hf : ∀ n, Set.MapsTo (A.flipPair n) s s) :
      Set.MapsTo splitState s s

export SplitLaw (
  split_proj dist_split split_pack split_length split_shift split_run split_tensor split_swap
  split_preserves)

/-! ## Grading -/

section
variable {A : StateSpace} {X Q K : Type}

/-- Asymptotic translation towards quotient reading. -/
def raise (s : ℝ≥0) (x : A (Q × K)) : A (Q × K) :=
  letI := A.alphabet x
  (A.readRay Prod.fst).flow s x

/-- Finite-time grading circuit. -/
def gradeStep (s : ℝ≥0) (x : A (Q × K)) : A (Q × K) :=
  A.shift (splitQ (raise s x)) (-s) ⊠ splitK (raise s x)

/-- Infinite-time grading circuit. -/
def grade (x : A (Q × K)) : A (Q × K) :=
  letI : Nonempty (A (Q × K)) := ⟨x⟩
  limUnder atTop (fun s => gradeStep s x)

/-- Quotient output in chart $e$. -/
def gradeQuotient (e : X ≃ Q × K) (x : A X) : A Q :=
  splitQ (grade (run e x))

/-- Kernel output in chart $e$. -/
def gradeKernel (e : X ≃ Q × K) (x : A X) : A K :=
  splitK (grade (run e x))

end

class GradeLaw : Prop where
  tendsto_grade {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
      Tendsto (fun s => gradeStep s x) atTop (𝓝 (grade x))
  grade_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
      grade (run e x) = gradeQuotient e x ⊠ gradeKernel e x
  grade_length {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
      A.length (gradeQuotient e x) + A.length (gradeKernel e x) = A.length x
  gradeQuotient_length {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
      A.length (gradeQuotient e x) = - entropy x (fun p => (e p).1)
  dist_grade {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
      dist (gradeQuotient e x) (gradeQuotient e y) ^ 2 + dist (gradeKernel e x) (gradeKernel e y) ^ 2 ≤ dist x y ^ 2
  gradeQuotient_allQ {A : StateSpace} {X : Type} (x : A X) :
      gradeQuotient (allQ X) x = x
  gradeKernel_allK {A : StateSpace} {X : Type} (x : A X) :
      gradeKernel (allK X) x = x
  dist_gradeQuotient {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
      dist (gradeQuotient e x) (gradeQuotient e y) ≤ dist x y
  gradeQuotient_shift {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (s : ℝ) :
      gradeQuotient e (A.shift x s) = A.shift (gradeQuotient e x) s
  gradeQuotient_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (q : A Q) (k : A K) :
      gradeQuotient e (run e.symm (q ⊠ k)) = q
  gradeQuotient_anchor (A : StateSpace) {X Q K : Type} [Alphabet X] [Alphabet Q] (e : X ≃ Q × K) (s : ℝ) :
      gradeQuotient e (A.anchor X s) = A.anchor Q s
  gradeQuotient_zip {A : StateSpace} {X Q K Y R L : Type}
      (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
      gradeQuotient (zipChart e d) (x ⊠ y) = gradeQuotient e x ⊠ gradeQuotient d y
  dist_gradeKernel {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
      dist (gradeKernel e x) (gradeKernel e y) ≤ dist x y
  gradeKernel_shift {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (s : ℝ) :
      gradeKernel e (A.shift x s) = A.shift (gradeKernel e x) s
  gradeKernel_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (q : A Q) (k : A K) :
      gradeKernel e (run e.symm (q ⊠ k)) = k
  gradeKernel_anchor (A : StateSpace) {X Q K : Type} [Alphabet X] [Alphabet K] (e : X ≃ Q × K) (s : ℝ) :
      gradeKernel e (A.anchor X s) = A.anchor K s
  gradeKernel_zip {A : StateSpace} {X Q K Y R L : Type}
      (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
      gradeKernel (zipChart e d) (x ⊠ y) = gradeKernel e x ⊠ gradeKernel d y
  gradeQuotient_run {A : StateSpace} {X Q K Y R L : Type} (e : X ≃ Q × K) (d : Y ≃ R × L)
      (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
      (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
      gradeQuotient d (run f x) = run g (gradeQuotient e x)
  gradeKernel_run {A : StateSpace} {X Q K Y R L : Type} (e : X ≃ Q × K) (d : Y ≃ R × L)
      (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
      (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
      gradeKernel d (run f x) = run h (gradeKernel e x)
  raise_pack {A : StateSpace} {Q K : Type} (q : A Q) (k : A K) (s : ℝ≥0) :
      raise s (q ⊠ k) = A.shift q s ⊠ k
  entropy_grade {A : StateSpace} {X Q K R L : Type} (e : X ≃ Q × K) (x : A X) (f : Q → R) (g : K → L) :
      entropy (gradeQuotient e x) f + entropy (gradeKernel e x) g ≤
      entropy x (fun p => (f (e p).1, g (e p).2))
  entropy_gradeQuotient {A : StateSpace} {X Q K R : Type} (e : X ≃ Q × K) (x : A X) (f : Q → R) :
      entropy (gradeQuotient e x) f ≤ entropy x (fun p => f (e p).1)
  entropy_gradeKernel {A : StateSpace} {X Q K R : Type} (e : X ≃ Q × K) (x : A X) (f : K → R) :
      entropy (gradeKernel e x) f ≤ entropy x (fun p => f (e p).2)

export GradeLaw (
  tendsto_grade grade_pack grade_length gradeQuotient_length dist_grade gradeQuotient_allQ gradeKernel_allK
  dist_gradeQuotient gradeQuotient_shift gradeQuotient_pack gradeQuotient_anchor gradeQuotient_zip dist_gradeKernel gradeKernel_shift
  gradeKernel_pack gradeKernel_anchor gradeKernel_zip gradeQuotient_run gradeKernel_run raise_pack entropy_grade
  entropy_gradeQuotient entropy_gradeKernel)

/-! ## D4 and consequences -/

/-- Lower output of comparator on (x,y). -/
def lowOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) : A X :=
  gradeQuotient (diffChart X) (x ⊠ y)

/-- Higher output. -/
def highOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) : A X :=
  gradeKernel (diffChart X) (x ⊠ y)

class FlagLaw : Prop where
  defect_grade {A : StateSpace} {X Q K Y R L : Type} [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
      {e : X ≃ Q × K} {d : Y ≃ R × L}
      {f : X → Y} {g : Q → R} {h : K → L} (hd : GoodChart d)
      (H : Triangular e d f g h) {x : A X} {y : A Y}
      {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
      defect g (gradeQuotient e x) (gradeQuotient d y) +
      defect h (gradeKernel e x) (gradeKernel d y) ≤ defect f x y
  displacement_grade {A : StateSpace} {X Q K Y R L : Type}
      [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
      {e : X ≃ Q × K} {d : Y ≃ R × L}
      {f : X → Y} {g : Q → R} {h : K → L} (hd : GoodChart d)
      (H : Triangular e d f g h) {x : A X} {y : A Y}
      {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
      displacement g (gradeQuotient e x) (gradeQuotient d y) ^ 2 +
      displacement h (gradeKernel e x) (gradeKernel d y) ^ 2 ≤ displacement f x y ^ 2
  Lower_gradeQuotient {A : StateSpace} {X Q K : Type} {l : ℝ} {x : A X} (hx : Lower l x) (e : X ≃ Q × K) :
      Lower l (gradeQuotient e x)
  Lower_gradeKernel {A : StateSpace} {X Q K : Type} {l : ℝ} {x : A X} (hx : Lower l x) (e : X ≃ Q × K) :
      Lower l (gradeKernel e x)
  upper_gradeQuotient_mix {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X)
      {u : ℝ} {y : A Y} (hy : Upper u y) :
      Upper u (gradeQuotient (mixQuot f) (x ⊠ y))
  Caps_gradeQuotient {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {l u : ℝ} {x : A X} (hx : Caps l u x)
      {e : X ≃ Q × K} (he : GoodChart e) :
      Caps l u (gradeQuotient e x)
  gradeQuotient_section {A : StateSpace} {X Q K Y R L : Type}
      [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      (d : Y ≃ R × L) (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
      (H : Triangular d e f.symm g.symm h.symm)
      {x : A X} {l u : ℝ} (hx : Caps l u x) :
      gradeQuotient d (run f x) = run g (gradeQuotient e x)
  Caps_gradeKernel {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {l u : ℝ} {x : A X} (hx : Caps l u x)
      {e : X ≃ Q × K} (he : GoodChart e) :
      Caps l u (gradeKernel e x)
  gradeKernel_section {A : StateSpace} {X Q K Y R L : Type}
      [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      (d : Y ≃ R × L) (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
      (H : Triangular d e f.symm g.symm h.symm)
      {x : A X} {l u : ℝ} (hx : Caps l u x) :
      gradeKernel d (run f x) = run h (gradeKernel e x)
  length_lowOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
      A.length (lowOut x y) = A.length x - D x y
  length_highOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
      A.length (highOut x y) = A.length y + D x y
  Caps_lowOut {A : StateSpace} {X : Type} [AddCommGroup X] {l u l' u' : ℝ} {x y : A X}
      (hx : Caps l u x) (hy : Caps l' u' y) :
      Caps (min l l') (min u u') (lowOut x y)
  Caps_highOut {A : StateSpace} {X : Type} [AddCommGroup X] {l u l' u' : ℝ} {x y : A X}
      (hx : Caps l u x) (hy : Caps l' u' y) :
      Caps (max l l') (max u u') (highOut x y)
  dist_gradeQuotient_mix {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
      {l : ℝ} {x : A X} (hx : Lower l x) (t : ℝ) :
      dist (gradeQuotient (mixQuot id) (x ⊠ A.anchor X t)) x ≤ displacement id (A.anchor X t) x
  separation {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {l u : ℝ} {e : X ≃ Q × K} (he : GoodChart e)
      {x : A X} (hx : Caps l u x) {s : ℝ≥0} (hs : u-l ≤ s) :
      dist (raise s (run e x)) (A.shift (gradeQuotient e x) s ⊠ gradeKernel e x) ≤ 6 * displacement id x x
  defect_gradeQuotient_out {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
      (e : X ≃ Q × K) (x : A X) (y : A Y) (f : Q → Y) :
      defect f (gradeQuotient e x) y ≤ defect (fun p => f (e p).1) x y
  defect_gradeKernel_in {A : StateSpace} {X Q K Y : Type} [AddCommGroup Q] [AddCommGroup K] [AddCommGroup Y]
      {e : Y ≃ Q × K} (he : GoodChart e)
      (x : A X) (y : A Y) (f : X → K) :
      defect f x (gradeKernel e y) ≤ defect (fun p => e.symm (0, f p)) x y
  defect_gradeQuotient_in {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      {l u : ℝ} {x : A X} (hx : Caps l u x) :
      defect (fun p => (e p).1) x (gradeQuotient e x) ≤ D x x
  defect_gradeKernel_out {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      {l u : ℝ} {x : A X} (hx : Caps l u x) :
      defect (fun k => e.symm (0, k)) (gradeKernel e x) x ≤ D x x
  dist_capUpper {A : StateSpace} {X Y : Type} [AddCommGroup Y] [Alphabet Y]
      (e : X ≃ Y) {l : ℝ} {x : A X} (hx : Lower l x) (t : ℝ) :
      dist (gradeQuotient (mixQuot e) (x ⊠ A.anchor Y t)) (run e x) ≤
      displacement id (A.anchor Y t) (run e x)

export FlagLaw (
  defect_grade displacement_grade upper_gradeQuotient_mix gradeQuotient_section gradeKernel_section length_lowOut
  length_highOut dist_gradeQuotient_mix separation defect_gradeQuotient_out defect_gradeKernel_in defect_gradeQuotient_in
  defect_gradeKernel_out dist_capUpper)

alias Lower.gradeQuotient := FlagLaw.Lower_gradeQuotient
alias Lower.gradeKernel := FlagLaw.Lower_gradeKernel
alias Caps.gradeQuotient := FlagLaw.Caps_gradeQuotient
alias Caps.gradeKernel := FlagLaw.Caps_gradeKernel
alias Caps.lowOut := FlagLaw.Caps_lowOut
alias Caps.highOut := FlagLaw.Caps_highOut

/-- Calculus theorem bundle. Assembly node. -/
class Facts : Prop extends Reading, DefectLaw, ControlLaw, SplitLaw, GradeLaw, FlagLaw

end StateSpace

end OAI.NumberTheory.Transcendence.Schanuel
