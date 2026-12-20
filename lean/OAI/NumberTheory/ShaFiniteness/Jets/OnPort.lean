module

public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Op.Block

/-!
# Operators on spectator subports
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.OnPort

open OAI.NumberTheory.RankCircuits NSA Pas Op

variable {S A B : NSA.Obj.{0}} {K : Type} [Field K]
  {p : HP S A} {q : HP S B} {f g : Op S K Gate}

lemma larger {q' : HP A B} (h : OnPort (hpSub p q') f) : OnPort p f := by
  obtain ⟨f,rfl⟩ := h
  rw [inflate_subport]
  exact ⟨_,rfl⟩

variable [HIdx S] [HIdx A]

lemma commute [Nonempty S] [HIdx B] (hf : OnPort p f) (hp : f.Pure)
    (hg : OnPort q g) (ho : hpOrth p q) : Commute f g := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨g,rfl⟩ := hg
  rw [inflate_pure] at hp
  exact hp.commute_inflate ho _

lemma mul (hf : OnPort p f) (hg : OnPort p g) : OnPort p (f*g) := by
  obtain ⟨f,rfl⟩ := hf; obtain ⟨g,rfl⟩ := hg
  exact ⟨_,inflate_mul ..⟩

lemma one : OnPort p (1 : Op S K Gate) := ⟨_,inflate_one ..⟩

lemma gate (g : Gate) : OnPort p (Op.gate g : Op S K Gate) := ⟨_, inflate_gate ..⟩

variable {ι : Type}

lemma block (b : A ⟶ᵢ fixed ι) (i : ι) :
    OnPort p (Op.block (icomp b (hpGet p)) i : Op S K Gate) := ⟨_, inflate_block ..⟩

lemma blocks (b : A ⟶ᵢ fixed ι) (s : Set ι) :
    OnPort p (Op.blocks (icomp b (hpGet p)) s : Op S K Gate) := ⟨_, inflate_blocks ..⟩

end OAI.NumberTheory.ShaFiniteness.Jets.OnPort
