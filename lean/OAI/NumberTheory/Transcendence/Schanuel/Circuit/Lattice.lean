module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Basic

/-!
# Compatibility with calls

The interface combines gates preserving the `Book`, additive volume
on parallel products, and compatibility of products with sup, inf, and
shift, *in either slot separately*. With the metric price formula
this implies `IsometricGates`.

Derived lemmas in `LatticeAction`: `call_run`, `gap_pack_right`,
`le_pack_left`, `strip_pack`, etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open ShiftedLattice

variable {R : Type*} [GateSystem R]
variable (X : R → Type*) [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]

class LatticeAction : Prop where
  vol_run {A B} (g : A ⇝ B) (x : X A) :
    vol (run g x) = vol x
  run_sup {A B} (g : A ⇝ B) (x y : X A) :
    run g (x ⊔ y) = run g x ⊔ run g y
  run_inf {A B} (g : A ⇝ B) (x y : X A) :
    run g (x ⊓ y) = run g x ⊓ run g y
  run_shift {A B} (g : A ⇝ B) (x : X A) (s : ℝ) :
    run g (shift x s) = shift (run g x) s
  vol_pack {A B} (x : X A) (y : X B) :
    vol (x ⊠ y) = vol x + vol y
  sup_pack {A B} (x y : X A) (z : X B) :
    (x ⊔ y) ⊠ z = (x ⊠ z) ⊔ (y ⊠ z)
  inf_pack {A B} (x y : X A) (z : X B) :
    (x ⊓ y) ⊠ z = (x ⊠ z) ⊓ (y ⊠ z)
  shift_pack {A B} (x : X A) (s : ℝ) (z : X B) :
    shift x s ⊠ z = shift (x ⊠ z) s

namespace LatticeAction

attribute [simp] vol_run vol_pack

variable {X} [LatticeAction X] {A B : R}

@[simp] theorem gap_run (g : A ⇝ B) (x y : X A) :
    gap (run g x) (run g y) = gap x y := by
  rw [gap, ← run_sup, vol_run, vol_run]
  rfl

@[simp] theorem call_run (g : A ⇝ B) (x y : X A) :
    call (run g x) (run g y) = call x y := by
  funext
  rw [call, ← run_shift, gap_run]
  rfl

@[simp] theorem tail_run (g : A ⇝ B) (x y : X A) :
    tail (run g x) (run g y) = tail x y := by
  funext
  simp only [tail, call_run]

@[simp] theorem gap_pack_right (x y : X A) (z : X B) :
    gap (x ⊠ z) (y ⊠ z) = gap x y := by
  rw [gap, ← sup_pack, vol_pack, vol_pack, add_sub_add_right_eq_sub]
  rfl

@[simp] theorem call_pack_right (x y : X A) (z : X B) :
    call (x ⊠ z) (y ⊠ z) = call x y := by
  funext
  rw [call, ← shift_pack, gap_pack_right]
  rfl

@[simp] theorem tail_pack_right (x y : X A) (z : X B) :
    tail (x ⊠ z) (y ⊠ z) = tail x y := by
  funext
  simp only [tail, call_pack_right]

@[simp] theorem gap_pack_left (x : X A) (y z : X B) :
    gap (x ⊠ y) (x ⊠ z) = gap y z := by
  rw [← gap_run swapG, run_swap, run_swap, gap_pack_right]

@[simp] theorem call_pack_left (x : X A) (y z : X B) :
    call (x ⊠ y) (x ⊠ z) = call y z := by
  rw [← call_run swapG, run_swap, run_swap, call_pack_right]

@[simp] theorem tail_pack_left (x : X A) (y z : X B) :
    tail (x ⊠ y) (x ⊠ z) = tail y z := by
  rw [← tail_run swapG, run_swap, run_swap, tail_pack_right]

@[simp] theorem le_run (g : A ⇝ B) (x y : X A) :
    run g x ≤ run g y ↔ x ≤ y := by
  rw [← gap_eq_zero, gap_run, gap_eq_zero]

@[simp] theorem le_pack_right (x y : X A) (z : X B) :
    x ⊠ z ≤ y ⊠ z ↔ x ≤ y := by
  rw [← gap_eq_zero, gap_pack_right, gap_eq_zero]

@[simp] theorem le_pack_left (x : X A) (y z : X B) :
    x ⊠ y ≤ x ⊠ z ↔ y ≤ z := by
  rw [← gap_eq_zero, gap_pack_left, gap_eq_zero]

@[simp] theorem strip_run (g : A ⇝ B) (x y : X A) (s : ℝ) :
    Strip (run g x) (run g y) s ↔ Strip x y s := by
  rw [strip_iff, call_run, call_run, ← strip_iff]

@[simp] theorem strip_pack_right (x y : X A) (z : X B) (s : ℝ) :
    Strip (x ⊠ z) (y ⊠ z) s ↔ Strip x y s := by
  rw [strip_iff, call_pack_right, call_pack_right, ← strip_iff]

@[simp] theorem strip_pack_left (x : X A) (y z : X B) (s : ℝ) :
    Strip (x ⊠ y) (x ⊠ z) s ↔ Strip y z s := by
  rw [strip_iff, call_pack_left, call_pack_left, ← strip_iff]

theorem strip_pack {x y : X A} {x' y' : X B} {s t : ℝ}
    (h : Strip x y s) (h' : Strip x' y' t) : Strip (x ⊠ x') (y ⊠ y') (s + t) :=
  ((strip_pack_right ..).mpr h).trans ((strip_pack_left ..).mpr h')

theorem le_pack {x y : X A} {x' y' : X B}
    (h : x ≤ y) (h' : x' ≤ y') : x ⊠ x' ≤ y ⊠ y' :=
  ((le_pack_right ..).mpr h).trans ((le_pack_left ..).mpr h')

theorem gap_pack_le (x y : X A) (x' y' : X B) :
    gap (x ⊠ x') (y ⊠ y') ≤ gap x y + gap x' y' := by
  calc
    _ ≤ _ := gap_triangle _ (y ⊠ x') _
    _ = _ := by rw [gap_pack_right, gap_pack_left]

theorem call_pack_le (x y : X A) (x' y' : X B) (s t : ℝ) :
    call (x ⊠ x') (y ⊠ y') (s + t) ≤ call x y s + call x' y' t := by
  calc
    _ ≤ _ := call_triangle _ (y ⊠ x') _ s t
    _ = _ := by rw [call_pack_right, call_pack_left]

theorem run_clip (g : A ⇝ B) (x y : X A) (s : ℝ) :
    run g (clip x y s) = clip (run g x) (run g y) s := by
  simp only [clip, run_sup, run_inf, run_shift]

theorem clip_pack (x y : X A) (s : ℝ) (z : X B) :
    clip x y s ⊠ z = clip (x ⊠ z) (y ⊠ z) s := by
  simp only [clip, sup_pack, inf_pack, shift_pack]

theorem pack_sup (x : X A) (y z : X B) :
    x ⊠ (y ⊔ z) = (x ⊠ y) ⊔ (x ⊠ z) := by
  apply run_injective swapG
  rw [run_sup, run_swap, run_swap, run_swap, sup_pack]

theorem pack_inf (x : X A) (y z : X B) :
    x ⊠ (y ⊓ z) = (x ⊠ y) ⊓ (x ⊠ z) := by
  apply run_injective swapG
  rw [run_inf, run_swap, run_swap, run_swap, inf_pack]

theorem pack_shift (x : X A) (y : X B) (s : ℝ) :
    x ⊠ shift y s = shift (x ⊠ y) s := by
  apply run_injective swapG
  rw [run_shift, run_swap, run_swap, shift_pack]

theorem pack_clip (x : X A) (y z : X B) (s : ℝ) :
    x ⊠ clip y z s = clip (x ⊠ y) (x ⊠ z) s := by
  apply run_injective swapG
  rw [run_clip, run_swap, run_swap, run_swap, clip_pack]

@[simp] theorem vol_vac : vol (vac (X := X)) = 0 := by
  let z : X unitR := vac
  apply add_right_cancel (b := vol z)
  rw [zero_add, ← vol_pack, ← vol_run leftG, run_left]

theorem rig [∀ A, MetricSpace (X A)] [∀ A, Priced (X A)] : IsometricGates X where
  dist_run g x y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [Priced.dist_sq, call_run]
  dist_pack_right x y z := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [Priced.dist_sq, call_pack_right]

end LatticeAction

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
