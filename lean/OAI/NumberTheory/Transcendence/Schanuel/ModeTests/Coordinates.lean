module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Pullback
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.PolynomialBound
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Tail

/-! # Evaluating a single coordinate (§K5)

After a tuned array goes through a slot, it remains tuned. Norms
on the slot scale can then be compared: we get an adequate signal
there, even for macroscopically growing slot counts.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Window Filter ShiftedLattice Matrix

section Slot

variable {P : ℕ} [NeZero P] (j : Fin P)
    (m : ℕ → ℕ) [∀ i, NeZero (m i)] (X : Frame ℕ)

private lemma adj {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {f : B → A} (hf : Function.Injective f) :
    CanPull (rd f)ᴴ := by
  convert CanPull.cols hf using 1
  ext i j
  rw [rd_adjoint_apply]
  simp [one_apply,eq_comm]

lemma CanPull.blot (b : ℕ) : CanPull (Window.blot j m X b) := by
  rw [Window.blot,cut,←conjTranspose_one,←conjTranspose_kronecker,rd_tensor]
  exact adj ((seat_inj ..).prodMap Function.injective_id)

omit [NeZero P] in
lemma CanPush.read (b : ℕ) : CanPush (Window.read j m X b) := by
  rw [Window.read,see,rd_tensor]
  exact CanPush.rows ((slot_inj ..).prodMap Function.injective_id)

end Slot

def DistanceTest.unroll (X : Rack) (r : ℕ → ℝ)
    (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    DistanceTest (Modes X width) where
  mat n b := ModeTests.unroll (r n) (width n b) (X n b)
  surj _ _ := surj_unroll _ _

variable [Sound] {p : Plan} {f : SelectedScales p} {D : Dim}
    (X : Rack) (r : ℕ → ℝ)
    (P : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
    [∀ n, NeZero (P n)] [∀ n b, NeZero (m n b)]
    (j : ∀ n, Fin (P n))

def DistanceTest.slot : DistanceTest (Modes X m) where
  mat n b := diagonal fun i => mark (r n) (port (j n) (m n b) i.1)
  surj _ _ := surj_mark _ _

lemma Reads.slot {d : ℕ → Bulk ℕ}
    {x : Wave f d (fun n => Modes X (full P m) n)}
    (hx : Reads f D d _ x) :
    Reads f D d (fun n => Modes X m n)
      (fun i s => latRun (m := m _) (X := X _) (j _) (x i s)) :=
  (hx.pull _ _ (fun n => blot_inj (j n) (m n) (X n)) (fun _ _ => CanPull.blot ..)).push
    _ _ (fun n => read_surj (j n) (m n) (X n)) (fun _ _ => CanPush.read ..)

lemma Tuned.slot {x : On f (Modes X (full P m))}
    (hx : Tuned f D _ (DistanceTest.unroll X r _) x)
    (y : On f (Modes X m))
    (Fits : ∀ i s, (f.env i s).Fits (Modes X (full P m) (f.n i)).bulk
      (Modes X m (f.n i)).bulk)
    (he : ∀ i s t,
      latRun (m := m _) (X := X _) (j (f.n i)) ((shift (x i s).val t).rescale (Fits i s)) =
        shift (y i s).val t) :
    Tuned f D _ (DistanceTest.slot X r P m j) y := by
  intro t
  refine (((hx t).rescale Fits).slot X P m j).congr (.of_forall fun i s => ?_)
  rw [← he, Lat.rescale_push]
  exact latRun_diagonal (s := fun _ a => mark (r (f.n i)) a.1) _ _
    (fun _ _ => mark_ne_zero _ _)

omit [Sound] in
lemma dim_modes (n b : ℕ) :
    (Modes X m).dim n b = m n b * X.dim n b := by
  rw [← rack_dim]
  exact Rack.dim_prod (fun k => rack (m k)) X n b

omit [Sound] in
lemma Signal.slot (hf : Matched f) (hx : p.Sized X)
    (hp : ∀ᶠ n in p.U, (P n : ℝ) ≤ 2 * p.h n ^ 3)
    (hm : p.Fits (fun n b => m n b)) :
    Signal f (Modes X (full P m)).dim (fun n => (Modes X m n).bulk) where
  matched := hf
  fits := by
    apply (((Plan.Fits.constCloud (fun n => P n)).mul hm).mul hx.fits).congr
    refine .of_forall fun n => .of_forall fun b => ?_
    rw [dim_modes,full,Nat.cast_mul]
  ratio := by
    filter_upwards [hp] with n hn
    refine .of_forall fun b => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (Rack.dim_pos (Modes X m) n b).le)
    rw [dim_modes,dim_modes,full,Nat.cast_mul,mul_assoc]

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
