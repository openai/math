module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family
public import OAI.NumberTheory.Langlands.LatticeModifications.Shelf
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist

/-! # Regular families of frames -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Regular

open Matrix Coil _root_.OAI.NumberTheory.Langlands.Witt

variable {p : Nat.Primes} {Z : Type} {r : Subring (Z → FrameC p)}
  {ι : Type} [Fintype ι] [DecidableEq ι] {x y : Z → Fr p ι} (hr : UniformRing r)

local notation "res" => Frame.red p (Tilt p (Cp p))

include hr in
public lemma const (g : Fr p ι) : Regular r (fun _ => g) :=
  ⟨fun _ _ => hr.const _,fun _ _ => hr.const _,fun _ _ => rfl⟩

lemma mul_val (hx : Regular r x) (hy : Regular r y) (i j) :
    (fun z => (x z * y z).val i j) ∈ r := by
  have h := r.sum_mem (t := Finset.univ) (fun k _ => r.mul_mem (hx.val i k) (hy.val k j))
  convert h using 1
  funext z
  simp [Matrix.mul_apply]

public lemma inverse (hx : Regular r x) : Regular r (fun z => (x z)⁻¹) :=
  ⟨hx.inv, fun i j => by simp only [inv_inv]; exact hx.val _ _, fun z z' => by
    rw [map_inv,map_inv,hx.red z z']⟩

public lemma mul (hx : Regular r x) (hy : Regular r y) :
    Regular r (fun z => x z * y z) :=
  ⟨hx.mul_val hy, fun i j => by
    simp only [_root_.mul_inv_rev]
    exact hy.inverse.mul_val hx.inverse _ _, fun z z' => by
    rw [map_mul,map_mul,hx.red z z',hy.red z z']⟩

include hr in
public lemma pow (hx : Regular r x) (m : ℕ) :
    Regular r (fun z => x z ^ m) := by
  induction m with
  | zero => simpa using const hr (1 : Fr p ι)
  | succ _ ih => simp only [pow_succ]; exact ih.mul hx

lemma turn_red {a b : FrameC p} (h : res a = res b) (k : ℤ) :
    res (turn p k a) = res (turn p k b) := by
  induction k using Int.induction_on with
  | zero => simpa [turn_zero] using h
  | succ k ih =>
    rw [add_comm,turn_add, turn_add,turn_one,Frame.red_frob,Frame.red_frob,ih]
  | pred k ih =>
    apply Laurent.frob.injective
    rw [← Frame.red_frob,← Frame.red_frob,← turn_one,← turn_add, ← turn_add,
      add_comm,sub_add_cancel]
    exact ih

include hr in
public lemma twist (hx : Regular r x) (k) :
    Regular r (fun z => twist p k (x z)) := by
  refine ⟨fun i j => hr.turn (hx.val i j) _,fun i j => ?_,fun z z' => ?_⟩
  · simp only [← map_inv]
    exact hr.turn (hx.inv i j) _
  · ext i j
    exact turn_red (a := (x z).val i j) (b := (x z').val i j)
      (congrArg (fun g => g.val i j) (hx.red z z')) k

public lemma dual {n} {x : Z → Fr p (Fin n)} (hx : Regular r x) :
    Regular r (fun z => MGL.contragredient (x z)) := by
  refine ⟨fun i j => hx.inv j i, fun i j => hx.val j i, fun z z' => ?_⟩
  ext i j
  exact congrArg (fun g => g.val j i) (hx.inverse.red z z')

variable {n : ℕ} {E B : Type} (s : Shelf ι n E B) {u : Z → B → Gauge n E (FrameC p)}

include hr

lemma fill_val (hu : ∀ b e, Regular r (fun z => u z b e)) (i j) :
    (fun z => (s.fill (u z)).val i j) ∈ r := by
  induction i,j using s.entry_induction with
  | diag =>
    simp only [Shelf.fill_diag]
    exact (hu _ _).val _ _
  | other _ _ _ _ hj =>
    simp only [Shelf.fill_other _ _ hj]
    exact hr.const _
  | row _ _ hi =>
    simp only [Shelf.fill_row _ _ hi]
    exact hr.const _

public lemma fill (hu : ∀ b e, Regular r (fun z => u z b e)) :
    Regular r (fun z => s.fill (u z)) := by
  refine ⟨fill_val hr s hu, fun i j => ?_, fun z z' => ?_⟩
  · simp only [← map_inv]
    exact fill_val hr s (u := fun z => (u z)⁻¹) (fun b e => (hu b e).inverse) i j
  · rw [s.map_fill,s.map_fill]
    exact congrArg s.fill (funext fun b => funext fun e => (hu b e).red z z')

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Regular
