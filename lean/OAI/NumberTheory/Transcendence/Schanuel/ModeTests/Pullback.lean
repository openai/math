module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Distances
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber

/-! # Conditioning readable waves by arithmetic pullbacks (§K5)

A pull can be financed if we have a constant-cost split: one paid push
and fiber suffice; the inverse is only used semantically.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Matrix Filter ShiftedLattice

variable [Sound]

lemma Decode.fiber {W : Env ℕ} {d : Bulk ℕ} {X Y : Frame ℕ}
    {σ : ℕ → Places.Arch} {r : ∀ b, Trace ((X.sum Y) b)} {x : Lat W d (X.sum Y)}
    (h : Decode σ r x) :
    Decode σ (fun b => (r b).fiber) (x.pull Y _ (fun _ => Inj.inr ..)) := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨p.fiber,p.fiber_lat,fun b => ?_⟩
  rw [Rep.fiber_pp,hp,Trace.eval_fiber]

private lemma pull_after_split {W : Env ℕ} {d : Bulk ℕ} {X Y Z : Frame ℕ}
    (y : Lat W d Y) (M : Mats Y X) (A : Mats (Z.sum X) Y)
    (hm : ∀ b, Inj (M b)) (ha : ∀ b, Surj (A b)) (hi : ∀ b, Inj (A b))
    (hp : ∀ b v, A b *ᵥ M b *ᵥ v = PP.pad _ v) :
    (y.push (Z.sum X) A ha).pull X _ (fun _ => Inj.inr ..) = y.pull X M hm := by
  choose N h using fun b => (ha b).right
  have k b : N b * A b = 1 := by
    refine ext_iff_mulVec.mpr fun v => hi b ?_
    rw [← mulVec_mulVec,mulVec_mulVec _ _ (N b),h,one_mulVec,one_mulVec]
  rw [Lat.push_eq_pull _ _ _ N ha (fun b => Inj.of_left (h b)) h k, Lat.pull_pull]
  apply Lat.pull_congr
  refine .of_forall fun b => ext_iff_mulVec.mpr fun v => hi b ?_
  rw [mulVec_mulVec,← Matrix.mul_assoc,h,Matrix.one_mul,
    fromRows_mulVec,one_mulVec,zero_mulVec,hp]
  rfl

namespace Reads

variable {p : Plan} {f : SelectedScales p} {D : Dim} {d : ℕ → Bulk ℕ} {X Y : ℕ → Frame ℕ}

lemma fiber {x : Wave f d (fun n => (X n).sum (Y n))}
    (hx : Reads f D d _ x) :
    Reads f D d Y (fun i s => (x i s).pull _ _ (fun _ => Inj.inr ..)) :=
  let ⟨_,hr,h⟩ := hx
  ⟨_, hr.fiber,h.mono fun _ k s => (k s).fiber⟩

lemma pull {y : Wave f d Y} (hy : Reads f D d Y y)
    (X : ℕ → Frame ℕ) (M : ∀ n, Mats (Y n) (X n))
    (hm : ∀ n b, Inj (M n b)) (hf : ∀ n b, CanPull (M n b)) :
    Reads f D d X (fun i s => (y i s).pull _ (M _) (hm _)) := by
  classical
  choose A hA using hf
  let Z n : Frame ℕ := { idx := fun b => (A n b).J }
  refine (hy.push (fun n => (Z n).sum (X n)) _ (fun n b => (A n b).surj) hA).fiber.congr ?_
  exact .of_forall fun i s => pull_after_split _ _ _ _ _
    (fun b => (A (f.n i) b).inj) (fun b => (A (f.n i) b).pad)

lemma inf {x y : Wave f d X} (hx : Reads f D d X x) (hy : Reads f D d X y) :
    Reads f D d X (fun i s => x i s ⊓ y i s) :=
  (hx.sum hy).pull X _ (fun _ _ => Inj.graph 1) (fun _ _ => CanPull.diag _)

end Reads

private lemma push_inf {W : Env ℕ} {d : Bulk ℕ} {X : Frame ℕ}
    (x y : Lat W d X) (M : Mats X X) (hm : ∀ b, Surj (M b)) :
    (x ⊓ y).push X M hm = x.push X M hm ⊓ y.push X M hm := by
  choose N h using fun b => (hm b).right
  have k b : N b * M b = 1 := mul_eq_one_comm.mp (h b)
  simp only [Lat.push_eq_pull _ _ _ N hm (fun b => Inj.of_left (h b)) h k, Lat.pull_inf]

lemma Tuned.inf {p : Plan} {f : SelectedScales p} {D : Dim} {X : Rack} {m : DistanceTest X} {x y : On f X}
    (hx : Tuned f D X m x) (hy : Tuned f D X m y) :
    Tuned f D X m (fun i s => x i s ⊓ y i s) := by
  intro t
  refine ((hx t).inf (hy t)).congr (.of_forall fun i s => ?_)
  rw [← push_inf, ← shift_inf]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
