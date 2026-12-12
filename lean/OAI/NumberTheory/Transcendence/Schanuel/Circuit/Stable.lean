module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Density
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Lattice

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open CAT ShiftedLattice

universe u v

section Spec

variable {R : Type u} [GateSystem R]
variable (X : R → Type v) [Wires X]
variable [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]

structure Station where
  Y : R → Type (max u v)
  [wires : Wires Y]
  [metric : ∀ A, MetricSpace (Y A)]
  [lattice : ∀ A, Lattice (Y A)]
  [book : ∀ A, Book (Y A)]
  [complete : ∀ A, CompleteSpace (Y A)]
  [space : ∀ A, Space (Y A)]
  [priced : ∀ A, Priced (Y A)]
  [market : LatticeAction Y]
  [saturated : Saturated Y]
  e : Enlargement X Y
  vol_send {A} (x : X A) : vol (e.send x) = vol x
  send_shift {A} (x : X A) (s : ℝ) : e.send (shift x s) = shift (e.send x) s
  send_sup {A} (x y : X A) : e.send (x ⊔ y) = e.send x ⊔ e.send y
  send_inf {A} (x y : X A) : e.send (x ⊓ y) = e.send x ⊓ e.send y

end Spec

class Stabilize : Prop where
  exists_station {R : Type u} [GateSystem R] [Coherent R]
    (X : R → Type v) [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
    [∀ A, Space (X A)] [∀ A, Priced (X A)] [LatticeAction X] :
    Nonempty (Station X)

variable {R : Type u} [GateSystem R] [Coherent R]
variable (X : R → Type v) [Wires X]
variable [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
variable [∀ A, Space (X A)] [∀ A, Priced (X A)] [LatticeAction X] [Stabilize.{u,v}]

def stationImpl : Station X :=
  (Stabilize.exists_station X).some

@[expose] def Stable : R → Type (max u v) :=
  (stationImpl X).Y

namespace Stable

instance : Wires (Stable X) := (stationImpl X).wires

variable {X} {A B : R}

instance : MetricSpace (Stable X A) := (stationImpl X).metric A
instance : Lattice (Stable X A) := (stationImpl X).lattice A
instance : Book (Stable X A) := (stationImpl X).book A
instance : Space (Stable X A) := (stationImpl X).space A
instance : CompleteSpace (Stable X A) := (stationImpl X).complete A
instance : Priced (Stable X A) := (stationImpl X).priced A
instance : LatticeAction (Stable X) := (stationImpl X).market
instance : Saturated (Stable X) := (stationImpl X).saturated
instance : IsometricGates (Stable X) := LatticeAction.rig

variable (X) in
def enlargement : Enlargement X (Stable X) :=
  (stationImpl X).e

/-- The inclusion of the original system in the stabilization. -/
@[expose] def pure : X A → Stable X A :=
  (enlargement X).send

@[simp] theorem pure_vac : pure (vac (X := X)) = vac :=
  (enlargement X).send_vac

theorem pure_run (g : A ⇝ B) (x : X A) : pure (run g x) = run g (pure x) :=
  (enlargement X).send_run ..

theorem pure_pack (x : X A) (y : X B) : pure (x ⊠ y) = pure x ⊠ pure y :=
  (enlargement X).send_pack ..

@[simp] theorem dist_pure (x y : X A) : dist (pure x) (pure y) = dist x y :=
  (enlargement X).dist_send ..

theorem isometry_pure : Isometry (pure : X A → Stable X A) :=
  (enlargement X).isometry_send

@[simp] theorem pure_inj {x y : X A} : pure x = pure y ↔ x = y :=
  isometry_pure.injective.eq_iff

theorem pure_chord (x y : X A) (t) :
    pure (chord x y t) = chord (pure x) (pure y) t :=
  isometry_pure.map_chord x y t

@[simp] theorem vol_pure (x : X A) : vol (pure x) = vol x :=
  (stationImpl X).vol_send x

theorem pure_shift (x : X A) (s : ℝ) : pure (shift x s) = shift (pure x) s :=
  (stationImpl X).send_shift ..

theorem pure_sup (x y : X A) : pure (x ⊔ y) = pure x ⊔ pure y :=
  (stationImpl X).send_sup ..

theorem pure_inf (x y : X A) : pure (x ⊓ y) = pure x ⊓ pure y :=
  (stationImpl X).send_inf ..

@[simp] theorem gap_pure (x y : X A) : gap (pure x) (pure y) = gap x y := by
  rw [gap, ← pure_sup, vol_pure, vol_pure]
  rfl

@[simp] theorem call_pure (x y : X A) : call (pure x) (pure y) = call x y := by
  funext
  rw [call, ← pure_shift, gap_pure]
  rfl

@[simp] theorem tail_pure (x y : X A) : tail (pure x) (pure y) = tail x y := by
  funext
  simp only [tail, call_pure]

@[simp] theorem pure_le {x y : X A} : pure x ≤ pure y ↔ x ≤ y := by
  rw [← gap_eq_zero, gap_pure, gap_eq_zero]

@[simp] theorem strip_pure (x y : X A) (s : ℝ) :
    Strip (pure x) (pure y) s ↔ Strip x y s := by
  rw [strip_iff, call_pure, call_pure, ← strip_iff]

theorem pure_clip (x y : X A) (s : ℝ) :
    pure (clip x y s) = clip (pure x) (pure y) s := by
  simp only [clip, pure_sup, pure_inf, pure_shift]

@[simp] theorem balanced_pure (x y : X A) :
    Balanced (pure x) (pure y) ↔ Balanced x y := by
  rw [Balanced, ← pure_pack, ← pure_pack, dist_pure, dist_pure]
  rfl

instance [Anchor X] : Anchor (Stable X) where
  basePt A := pure (basePt A)
  base_unit := by rw [Anchor.base_unit, pure_vac]
  base_pair A B := by rw [Anchor.base_pair, pure_pack]
  run_balanced g := by rw [← pure_run, balanced_pure]; exact Anchor.run_balanced g

theorem pure_basePt [Anchor X] :
    pure (basePt A) = (basePt A : Stable X A) := rfl

instance [Nonempty (X A)] : Nonempty (Stable X A) :=
  Nonempty.map pure inferInstance

/-! ## Density with spectators -/

theorem dense (y : Stable X A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : X (A ◇ B)), dist (y ⊠ pure b) (pure x) < ε :=
  (enlargement X).dense y hε

theorem dense_finset (s : Finset (Stable X A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B), ∀ y ∈ s, ∃ x : X (A ◇ B),
      dist (y ⊠ pure b) (pure x) < ε :=
  (enlargement X).dense_finset (fun y => y) s hε

theorem dense_many {ι : Type*} [Finite ι] {A : ι → R}
    (y : ∀ i, Stable X (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : ∀ i, X (A i ◇ B)),
      ∀ i, dist (y i ⊠ pure b) (pure (x i)) < ε :=
  (enlargement X).dense_many y hε

theorem dense_two {C : R} (y : Stable X A) (z : Stable X C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : X (A ◇ B)) (w : X (C ◇ B)),
      dist (y ⊠ pure b) (pure x) < ε ∧ dist (z ⊠ pure b) (pure w) < ε :=
  (enlargement X).dense_two y z hε

theorem run_congr {g h : A ⇝ B}
    (heq : ∀ (C : R) (x : X (A ◇ C)), run (g ⨷ idG) x = run (h ⨷ idG) x)
    (y : Stable X A) : run g y = run h y :=
  (enlargement X).run_congr heq y

end Stable

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
