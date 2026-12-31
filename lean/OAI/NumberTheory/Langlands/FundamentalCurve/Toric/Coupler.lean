module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.CabCut
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Integral epimorphisms on registers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith}

structure Coupler (A B : Reg R) where
  map : Mor A.b.gen B.b.gen
  int : A.b.Integral B.b map
  epi : map.Epic

variable {A B C D : Reg R}

def Link.wire (e : Link A B) : Coupler A B := ⟨_, e.fits.1, e.iso.hom_epic⟩

namespace Coupler

def seq (f : Coupler A B) (g : Coupler B C) : Coupler A C :=
  ⟨_, f.int.seq g.int, f.epi.seq g.epi⟩

def id (A : Reg R) := (Link.refl A).wire

def aim (f : Coupler A B) (x : A.Cut) : B.Cut := f.map.push x

lemma aim_seq (f : Coupler A B) (g : Coupler B C) (x) :
    (f.seq g).aim x = g.aim (f.aim x) := Mor.seq_push ..

lemma aim_id (x : A.Cut) : (id A).aim x = x := Mor.aid_push ..

lemma aim_wire (e : Link A B) (x) : e.wire.aim x = e.turn x := rfl

lemma mono (f : Coupler A B) : Monotone f.aim := f.map.push_mono

variable [NeutralTensor R]

def tensor (f : Coupler A B) (g : Coupler C D) : Coupler (A ⊗ᵣ C) (B ⊗ᵣ D) :=
  ⟨_, f.int.tensor g.int, f.epi.tensor g.epi⟩

lemma aim_tensor (f : Coupler A B) (g : Coupler C D) (x y) :
    (f.tensor g).aim (x ⊗ₓ y) = f.aim x ⊗ₓ g.aim y :=
  Sb.push_tensor ..

variable (f : Coupler (A ⊗ᵣ B) (C ⊗ᵣ D))

def pad (P : Reg R) : Coupler (A ⊗ᵣ B ⊗ᵣ P) (C ⊗ᵣ D ⊗ᵣ P) :=
  (Link.assoc A B P).symm.wire.seq
    ((f.tensor (id P)).seq (Link.assoc C D P).wire)

lemma aim_pad {P : Reg R} {x y z w} (h : f.aim (x ⊗ₓ y) ≤ z ⊗ₓ w) (t : P.Cut) :
    (f.pad P).aim (x ⊗ₓ y ⊗ₓ t) ≤ z ⊗ₓ w ⊗ₓ t := by
  rw [pad, aim_seq, aim_seq]
  simp only [aim_wire, Link.turn_unassoc, aim_tensor, aim_id]
  rw [← Link.turn_assoc]
  exact Mor.push_mono _ (Sb.tensor_mono h le_rfl)

end Coupler
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
