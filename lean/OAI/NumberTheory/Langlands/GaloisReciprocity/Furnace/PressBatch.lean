module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Batch

/-!
# Batching the partition projection shots (P8 A5)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open OrderDual ArithmeticIntersections _root_.MeasureTheory Set

variable {K : Sky} {S : Static} {R : Arith} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {D : Deck k b F} {A : Alphabet}
variable {L X : Shape K}


open Filter

variable {x : (F.slot L).Cut A} {N : D.Negative x} {ε t σ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {d : ι → Shot} {Y : κ → Shape K} {m : L.Partition Y}

/-- Pulse on indicators via hits. -/
def pulseCut (d : ι → Shot) (m : L.Partition Y)
    (x : (F.slot L).Cut A) (y : (F.slot X).Cut A) : ℝ :=
  hits (Y := fun _ => Y) d (fun _ j => (F.proj m j).cut x) y

structure Trial (D : Deck k b F) (d : ι → Shot) (m : L.Partition Y)
    (x : (F.slot L).Cut A) (X : Shape K) : Prop
    extends Batch (Y := fun _ => Y) d X (fun _ j => (F.proj m j).cut x) where
  uses : k.t.uses = Set.univ
  gathers (s) : (D s).Gathers
  flip : X.side = L.side.flip
  sep : L.Apart X

theorem FurnaceData.proj (h : FurnaceData D)
    (m : L.Partition Y) (x : (F.slot L).Cut A) (s : Side) (j : κ) :
    ∀ᶠ W in atTop, (D s).read ((F.proj m j).cut x) W ≤ (D s).read x W := by
  filter_upwards [eventually_gt_atTop (s.form L.thick).mass] with W hw
  rw [← (h.good s).read_into (m.mask j).starts hw ((F.proj m j).cut x)]
  exact h.mono s ((h.slot.into_le ..).mpr le_rfl) W

theorem Burn.pulse_lower [R.Coherent] (h : Burn D x ε) (tr : Trial D d m x X)
    (y : (F.slot X).Cut A) :
    (↑(pulseCut d m x y - (L.mass * X.mass * (F.reply X x).pair (Score2.ind y)
        + ε + (X.mass + L.otherMass) * X.otherMass)) : EReal)
      ≤ (F.fee X).bill y :=
  h.batch (tr.gathers _) tr.uses tr.toBatch tr.flip tr.sep
    (fun _ j => h.proj m x X.side j) y

theorem Slice.pulse_upper (h : Slice N ε t σ X) (tr : Trial D d m x X) :
    (F.fee X).bill ((F.reply X x).ge t) ≤
      ↑(X.energy + (ε + X.otherMass * σ)
        + L.mass * X.mass *
          (rk x - (F.resp x).pair (Score2.ind ((F.resp x).ge t)))
        - (pulseCut d m x (⊤ : (F.slot X).Cut A)
          - pulseCut d m x ((F.reply X x).ge t)) : ℝ) := by
  unfold Shape.otherMass Shape.mass
  rw [tr.flip, Side.flip_flip]
  refine h.sharp (h.batch (tr.gathers _) tr.toBatch fun _ j => ?_)
  filter_upwards [eventually_gt_atTop L.mass, eventually_ge_atTop (t * L.mass),
    h.proj m x L.side j] with W hw hw' hi
  exact hi.trans ((N.wide hw).symm.le.trans (N.stamp_le h.mem hw'))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
