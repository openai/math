module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Lamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Butterfly
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Chandelier

/-!
# Active tag program
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Crystal.Singer

/-- Parameters common to an emission. P exceeds E to allow shifts.
E exceeds H to reach back while keeping a through-tag even after slides. -/
structure Program where
  keys : Keys
  pad : ℝ
  pad_gt : 1 < pad
  scale : keys.Scale pad
  launches : Finset ℝ
  zero : 0 ∈ launches
  H : ℝ
  E : ℝ
  P : ℝ
  far : ℝ → ℝ
  pay : ℝ
  Hpos : 0 < H
  HE : H ≤ E
  Buffer : E + scale.need * H ≤ P
  pay_pos : 0 < pay
  near {g} : g ∈ keys.notes → 0 < g → pay ≤ far g
  late {g} : g ∈ keys.notes → 0 < g → P < far g * g

namespace Program

omit [GenericKit] [VelocityKit]

variable (D : Program)

lemma EP : D.E ≤ D.P :=
  (le_add_of_nonneg_right (mul_nonneg D.scale.need_pos.le D.Hpos.le)).trans D.Buffer

lemma Epos : 0 < D.E := D.Hpos.trans_le D.HE
lemma HP : D.H ≤ D.P := D.HE.trans D.EP
lemma Ppos : 0 < D.P := D.Hpos.trans_le D.HP

abbrev Key := D.keys.Key
abbrev Launch := {t // t ∈ D.launches}
def start : D.Launch := ⟨0, D.zero⟩

end Program

/-- Pay or lamp band. -/
def strip (r : Station I l y) (v : Viewport U) (a : Badge) (duration : ℝ) :
    Distance S I :=
  duration • rush r v.width a

abbrev cheap (a : Badge) (t : ℝ) : Tint := Pi.single a t
abbrev hot (a : Badge) (t g : ℝ) : Tint := cheap a t + Pi.single a g

namespace Role

/-- Emitting for an active letter (also allowing drum additions). -/
structure Emit (X : Role U r) (b : Audio f C P v) (e : Plays X.A k) (a : Badge)
    (N : Plinth r.v k) (D : Program) (n : ℕ) (δ : ℝ)
    (wax : Wax X b N) where
  tag (t : ℝ) (g : ℝ) : X.Tag b N
  pitch (i) (m : Pass N i) : Pitch
  plucked : On N U n fun i m =>
    pitch i m ∈ D.scale.book ∧
    ∀ t ∈ D.launches,
      Plucked (fun g => tag t g i m) (D.pad * X.cash b (cheap a t) i) (pitch i m) ∧
      ∀ g, Killed (v.width i * D.H) (tag t g i m).obj
  low (t) : t ∈ D.launches → ∀ g,
    Earns e (cheap a t) D.H n (strip r v a D.pay) (tag t g)
  high (t) : t ∈ D.launches → ∀ g ∈ D.keys.notes,
    Earns e (hot a t g) D.P n (strip r v a D.pay) (tag t g)
  lamp (t) : t ∈ D.launches → ∀ g ∈ D.keys.notes, 0 < g →
    Lamps e a (hot a t g) D.H D.E n (strip r v a (D.far g)) (tag t g) δ
  still : Still wax D.H n (tag 0 0)

end Role

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
