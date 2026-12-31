module

public import OAI.NumberTheory.Langlands.Rack.Transfer
public import OAI.NumberTheory.Langlands.Rack.Maximal
public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
public import OAI.NumberTheory.Langlands.Rack.Split
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Conducting passengers into a transfer

A conductor is a supply of good sample families on all rows,
in a fixed maximal rack of families with joint tests.
We will combine two kinds of passengers (mobile marker ramps
and passive probes) to go through one common transfer at their joint row.
Always using the origin at the outer sample.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Rack

variable {C : Ac.{0}} [Tensor C] [Rows C] {η : ℝ} {d : Split η} {S : LMS C}
    {A B : Row C}

structure Conductor (d : Split η) (S : LMS C) where
  g : Gens S d.Ω
  max : MaxRack d.J S g

namespace Conductor

lemma obtain_le {g : Gens S d.Ω} (h : Joint d.J S g) :
    ∃ c : Conductor d S, g ≤ c.g := by
  obtain ⟨m,le,hm⟩ := h.exists_max
  exact ⟨⟨m,hm⟩, le⟩

variable (c : Conductor d S)

/-- A ticket to move `x` to `y`. -/
def Has (x : d.B → S A) (y : S A) : Prop :=
  d.vec y x 0 ∈ c.g A

lemma exists_ark [TransferWorks.{0,0}] (A : Row C) :
    ∃ T : Ark (S A) d.B η, ∀ x y, c.Has x y → T.map x 0 = y := by
  obtain ⟨T,h⟩ := TransferWorks.result c.max.1 A
  exact ⟨d.ark T, fun x y hy => (Split.map_ark T y x 0).trans (h (.var hy))⟩

lemma has_zero (A : Row C) : c.Has (fun _ => 0) (0 : S A) := by
  have : d.vec (0 : S A) (fun _ => 0) 0 = fun _ => 0 :=
    funext fun i => by rcases i with _|(_|_) <;> rfl
  rw [Has, this]
  exact c.max.closed.const _

variable {c} {x : d.B → S A} {y : S A} {z : d.B → S B} {u : S B}

lemma Has.mul (h : c.Has x y) (h' : c.Has z u) :
    c.Has (fun i => S.mul (x i) (z i)) (S.mul y u) := by
  have : d.vec (S.mul y u) (fun i => S.mul (x i) (z i)) 0 =
      fun i => S.mul (d.vec y x 0 i) (d.vec u z 0 i) :=
    funext fun i => by
      rcases i with _|(_|_)
      · rfl
      · rfl
      · exact (S.mul_zero_zero ..).symm
  rw [Has, this]
  exact c.max.closed.mul h h'

lemma Has.act (h : c.Has x y) (e : A.Iso B) :
    c.Has (fun i => S.act e (x i)) (S.act e y) := by
  have : d.vec (S.act e y) (fun i => S.act e (x i)) 0 =
      fun i => S.act e (d.vec y x 0 i) :=
    funext fun i => by
      rcases i with _|(_|_)
      · rfl
      · rfl
      · exact (S.act_zero e).symm
  rw [Has, this]
  exact c.max.closed.act e h

lemma of_act (e : A.Iso B)
    (h : c.Has (fun i => S.act e (x i)) (S.act e y)) : c.Has x y := by
  simpa only [S.act_symm_act] using h.act e.symm

variable [DeleteAPI.{0,0}]

lemma delete_right
    (h : c.Has (fun i => S.mul (x i) (0 : S B)) (S.mul y (0 : S B))) :
    c.Has x y := by
  apply DeleteAPI.left c.max (y := fun _ => (0 : S B))
  · have : d.vec (S.mul y (0 : S B)) (fun i => S.mul (x i) 0) 0 =
        fun i => S.mul (d.vec y x 0 i) 0 :=
      funext fun i => by
        rcases i with _|(_|_)
        · rfl
        · rfl
        · exact (S.mul_zero_zero ..).symm
    rw [← this]
    exact h
  · exact .const _
  · intro
    simp [LMS.Centered]

lemma delete_left
    (h : c.Has (fun i => S.mul (0 : S B) (x i)) (S.mul (0 : S B) y)) :
    c.Has x y := by
  apply delete_right (B := B)
  simpa only [S.act_mulComm] using h.act (.mulComm ..)

end Conductor
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
