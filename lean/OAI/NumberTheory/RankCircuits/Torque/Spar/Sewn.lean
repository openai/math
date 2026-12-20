/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Fan

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


variable [PlaceAPI] {z : Archive}
  {s : Slot} {F : Cab z} {q : HParam} {k l : Steps z} {x y w : Paint z.Spect}


variable {b : Bit z.Spect}

lemma Rig.join (o : hpOrth F.air.home b) (a : Rig F s k) (a' : Rig F s l) :
    Rig F s (b.join k l) := by
  refine ⟨a.good,fun i => ?_, Bit.free_join o a.free a'.free⟩
  rcases b.join_cases k l i with h|h <;> rw [h.2]
  · exact a.small _
  · exact a'.small _

lemma Breeze.join (o : hpOrth F.air.home b) (a : Breeze F s x) (a' : Breeze F s y) :
    Breeze F s (b.join x y) := by
  refine ⟨a.good,fun i => ?_, Bit.free_join o a.free a'.free⟩
  rcases b.join_cases x y i with h|h <;> rw [h.2]
  · exact a.small _
  · exact a'.small _

section
omit [PlaceAPI]

lemma Agree.join (b : Bit z.Spect) (a : Agree s k x w) (a' : Agree s l y w) :
    Agree s (b.join k l) (b.join x y) w := by
  intro i
  have ne : (std true : fixed Bool) ≠ std false := by standardize; decide
  rcases b.join_cases k l i with h|h <;> rcases b.join_cases x y i with j|j <;> rw [h.2,j.2]
  · exact a i
  · exact (ne (j.1.symm.trans h.1)).elim
  · exact (ne (h.1.symm.trans j.1)).elim
  · exact a' i

lemma join_zero (b : Bit z.Spect) : b.join (0 : Paint z.Spect) 0 = 0 := by
  standardize; funext; simp

end


variable {m : ℕˢ}

structure Cut (F : Cab z) (f : Fan z s m) : Prop where
  orth : hpOrth F.air.home f.b
  left : Rig F s f.left
  right : Rig F s f.right

namespace Cut
variable {f : Fan z s m} (c : Cut F f)
include c

lemma line : Rig F s f.line := c.left.join c.orth c.right
lemma fly : Fly z s f.rotor := f.fly c.line.load

variable [Keeps z]

/-- Scalar signal. -/
lemma sew (port : F.PortEnd) (n : NS q)
    (a : Breeze F s x) (b : Breeze F s y) (fx : hpFree f.b x) (fy : hpFree f.b y)
    (u : ℝˢ)
    (sa : Agree s f.left x (iconst _ u)) (sb : Agree s f.right y (iconst _ u))
    (zipped : Floats z s (tack F s q f.line (f.b.join x y))) :
    Fog 2 (f.rotor.hook F.torch s • tack F s q f.left x)
      (tack F s q f.right y) := by
  have e := c.fly.splice (w:=iconst _ u) (x:=f.b.join x y) port (by rw [f.rotor_bit]; exact c.orth) n
  rw [f.rotor_k,f.left_eq,f.right_eq,f.rotor_bit] at e
  have h := e c.line (a.join c.orth b) (sa.join f.b sb)
    (by standardize; intro; intros; rfl) (by standardize; intro; intros; rfl) zipped
  rwa [Bit.take_left fx,Bit.take_right _ fy] at h
