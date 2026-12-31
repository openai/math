module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Roll
public import OAI.NumberTheory.Langlands.BL

/-! Reading a long vector through formal windows; pulling lattices back to the wheel. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Dial

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I} (d : Dial g)
variable {s t : ℝ} {X Y : g.world}

def spot (s : ℝ) (x : El X) : El (win s (d.roll X)) := d.clip X s x

lemma spot_down (h : s ≤ t) (x : El X) :
    down (d.roll X) h (d.spot t x) = d.spot s x :=
  (Mor.seq_apply (d.clip X t) (d.ι.map (down (d.roll X) h)) x).symm.trans
    (by rw [clip_down]; rfl)

lemma spot_tau (s t : ℝ) (x : El X) :
    d.spot s (d.τ t X x) = tau t (win s (d.roll X)) (d.spot s x) :=
  d.natural_apply t (d.clip X s) x

def seed (x : El X) : Tube (d.roll X) := by
  refine ⟨fun s => Pole.incl _ s (d.spot s x), ?_⟩
  intro s t h
  rw [Pole.lower_sub_incl h, spot_down]

lemma seed_eval (s : ℝ) (x : El X) :
    Tube.eval s (d.seed x) = Pole.incl _ s (d.spot s x) := rfl

def unbox {Z : d.D} (S : Sb Z) : Sb (d.ι Z) :=
  ⟨S.has, by
    obtain ⟨Y,f,e⟩ := S.isSb
    exact ⟨d.ι Y,d.ι.map f,e⟩⟩

def box {Z : d.D} (S : Sb (d.ι Z)) : Sb Z :=
  ⟨S.has, ⟨⟨S.obj,(d.short Z).sub S.incl_monic⟩, S.incl, fun _ => Sb.mem_iff⟩⟩

/-- Pullback lattice (on all lattices; intended below base). -/
def get (L : BL (d.roll X)) : Sb X where
  has x := d.seed x ∈ L
  isSb := by
    obtain ⟨t,S,rfl⟩ := L.exists_load
    exact ((d.clip X t).pull (d.unbox (S.atWin t))).isSb

lemma mem_get (L : BL (d.roll X)) (x : El X) :
    x ∈ d.get L ↔ d.seed x ∈ L := Iff.rfl

lemma get_load (t : ℝ) (S : Piece (d.roll X)) :
    d.get (BL.load t S) = (d.clip X t).pull (d.unbox (S.atWin t)) := rfl

def lat (S : Sb X) : BL (d.roll X) :=
  letI : Nonempty (BL (d.roll X)) := ⟨BL.base _⟩
  Classical.epsilon fun L => L ≤ BL.base _ ∧ d.get L = S

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
