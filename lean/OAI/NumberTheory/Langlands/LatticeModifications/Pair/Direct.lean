module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Vapor

/-!
# Reading θ with different explicit representatives

In the price comparison the identification at the repeated box must be
induced by θ. We can use θ obtained at componentwise representatives
differing via a wire iso (say from different implementations of sums).
Over the actual chosen representative we might then have only a span.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG
open scoped Ac

namespace Engine

variable {H : Ac.{0}} [Tensor H] {s : Format}
variable (e : Engine H s)

/-- Direct θ arrow as in `pairing`. -/
abbrev Direct (X : H) := Mor (e.real X) (e.box e.seed)

/-- Use θ with external spectator. -/
def onSpectator {X : H} (θ : e.Direct X) (v : H) :
    Mor (e.real (X ⊗ₒ v)) (e.box (e.w v)) :=
  (e.coeffAction.assoc e.one X v).inv ≫ₐ
    e.coeffAction.map θ (aid v) ≫ₐ (e.boxData.move e.seed v).hom

variable {X Y Z : H} (θ : e.Direct Y) (g : Mor Z X) (h : Mor Z Y)

abbrev asTheta : e.Theta X :=
  ⟨e.real Z, e.real.map g, e.real.map h ≫ₐ θ⟩

theorem asTheta_left (v : H) :
    (e.asTheta θ g h).inWire v =
      (e.coeffAction.assoc e.one Z v).hom ≫ₐ e.real.map (g ▷ₐ v) :=
  e.coeffAction.assoc_nat (aid e.one) g (aid v)

theorem asTheta_right (v : H) :
    (e.asTheta θ g h).inBox v =
      (e.coeffAction.assoc e.one Z v).hom ≫ₐ e.real.map (h ▷ₐ v) ≫ₐ
        e.onSpectator θ v := by
  have sq : e.coeffAction.map (e.real.map h) (aid v) ≫ₐ
      (e.coeffAction.assoc e.one Y v).hom =
      (e.coeffAction.assoc e.one Z v).hom ≫ₐ e.real.map (h ▷ₐ v) :=
    e.coeffAction.assoc_nat (aid e.one) h (aid v)
  rw [← Mor.seq_assoc, ← sq, Mor.seq_assoc, onSpectator, IsoA.hom_inv_seq,
    ← Mor.seq_assoc, ← BiAF.map_seq, Mor.aid_seq]
  rfl

end Engine

namespace Throttle

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {s : Format}
variable {b : Base (U.ranked (fun _ => H)).cat} {x : Station b s}
variable {K : BUP U C} {d : ∀ i, Device H s (C i).triCat}
variable (a : Throttle x K d)
variable {X : (U.ranked (fun _ => H)).cat} (θ : ∀ i, (d i).engine.Direct (X.rep i))

local notation "T" => U.ranked (fun _ => H)
local notation "R" => fasterReal a.ready
local notation "Q" => devicePlan U d

abbrev onFamily {v} (bv : Accel.SeedBulk K d v) :
    Mor (R (X ⊗ₒ v)) (a.box.raw (Accel.seedRep bv)) :=
  (Q).map _ _ fun i => (d i).engine.onSpectator (θ i) (v.rep i)

/-- Direct comparison condition with a wire change. -/
def Directly (f : Mor x.box X) : Prop :=
  ∀ v, ∃ (bv : Accel.SeedBulk K d v) (g : _),
    (a.identify v (Accel.seedRep bv) g).hom = (R).map (f ▷ₐ v) ≫ₐ a.onFamily θ bv

theorem on_raw_whiskerRight {Y Z : (T).cat}
    (f : ∀ i, Mor (Y.rep i) (Z.rep i)) (v : (T).cat) :
    (R).map ((T).map Y Z f ▷ₐ v) =
      (Q).map _ _ fun i => (d i).engine.real.map (f i ▷ₐ v.rep i) := by
  rw [← ULPlan.map_whiskerRight]
  exact (T).sendFamily_map (Q) _ _ a.ready _ _ _

/-- Build component comparison spans using roofs of wire changes.
Works even for a wire map, not just an iso. -/
theorem realizes_directly (f : Mor x.box X) (hf : a.Directly θ f) :
    ∃ ϕ, a.Realizes ϕ := by
  obtain ⟨Z, g, h, hg, eq⟩ := (T).roof f
  let ϕ := fun i => (d i).engine.asTheta (θ i) (g i) (h i)
  refine ⟨ϕ, fun v => ?_⟩
  obtain ⟨bv, e, he⟩ := hf v
  let t := fun i => (d i).coeffAction.assoc (d i).one (Z.rep i) (v.rep i)
  have hv : Accel.Admissible ϕ v :=
    (Q).ok_monic (fun i => (t i).hom) (fun i => (t i).hom_monic)
      ((Q).ok_rep (R (Z ⊗ₒ v)))
  -- The span legs can be read directly via realized roof legs in the fast step,
  -- upon using the action constraints (isomorphism i).
  let i := (Q).iso (Accel.src ϕ hv) (R (Z ⊗ₒ v)) t
  have il : a.left ϕ hv = i.hom ≫ₐ (R).map ((T).map Z x.box g ▷ₐ v) := by
    rw [a.on_raw_whiskerRight]
    change _ = ((Q).map _ _ _) ≫ₐ _
    rw [← ULPlan.map_seq]
    exact (Q).map_congr _ _ fun j => (d j).engine.asTheta_left ..
  have ir : a.right ϕ hv bv =
      i.hom ≫ₐ (R).map ((T).map Z X h ▷ₐ v) ≫ₐ a.onFamily θ bv := by
    rw [a.on_raw_whiskerRight, onFamily]
    change _ = ((Q).map _ _ _) ≫ₐ _
    erw [← ULPlan.map_seq, ← ULPlan.map_seq]
    exact (Q).map_congr _ _ fun j => (d j).engine.asTheta_right ..
  refine ⟨hv, bv, e, ?_, ?_⟩
  · rw [il]
    exact i.hom_epic.seq ((R).map_isIso ((tRight v).map_isIso hg)).epic
  · rw [il, he, ir, ← eq, wr_seq, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc]

end Throttle
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
