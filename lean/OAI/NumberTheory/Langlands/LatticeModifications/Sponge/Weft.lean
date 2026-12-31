module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Fabric
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Calories

/-!
# Orientation in a Year era
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Stereo Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable {U : UFrame I} {p : e.Buttons} {d : ℕ → ℕ} {t : Twin} {m : L.Records}

variable {S T : Finset ℕ}

/-- Choose which slot plays X (large). -/
def Orientation (t : Twin) (S T : Finset ℕ) : Prop :=
  (S = {t.x} ∧ T = {t.y}) ∨ (S = {t.y} ∧ T = {t.x})

theorem Orientation.xy (t : Twin) : Orientation t {t.x} {t.y} := Or.inl ⟨rfl, rfl⟩

theorem Orientation.flip (o : Orientation t S T) : Orientation t T S :=
  o.elim (fun a => Or.inr a.symm) (fun a => Or.inl a.symm)

theorem Orientation.bisects (o : Orientation t S T) (h : t.Good)
    {s : Station I} (eq : s.F = t.face) :
    Bisects s S T := by
  rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.bisects eq
  · exact (h.bisects eq).symm

variable (h : Tide.Ready U p d t m)
include h

lemma Orientation.primed (o : Orientation t S T) :
    Primed U p d (t.face.onSlots S) m := by
  rcases o with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rw [h.good.fx]; exact h.l
  · rw [h.good.fy]; exact h.r

lemma Orientation.nonempty (o : Orientation t S T) : (t.face.onSlots S).Nonempty := by
  obtain ⟨_, k⟩ := (o.primed h).age
  exact k.nonempty

lemma lamps_balanced (i) : (e.lamp m i).Balanced := by
  obtain ⟨_, k⟩ := h.l.age
  exact k.lamp i

lemma cal_slot
    {v : (Col → ℝ) → ℝ}
    (vp : Positive U m.kit (t.face.onSlots S) m.scale (e.machine m).book
      (fun i => (e.lamp m i).cost) v)
    (pos : ∀ x, (t.face.onSlots S).White x → 0 < v (fun c => x c)) :
    Calories ((m.station U t.face).onSlots S) (e.lamp m) (fun x => v (fun c => x c)) := by
  have scale : Tendsto (fun i => (e.lamp m i).eye.scale) U.f (𝓝 1) :=
    tendsto_const_nhds.congr' (.of_forall fun i => (lamps_balanced h i).scale.symm)
  exact Calories.of_positive vp rfl zero_lt_one scale pos fun _ _ => (one_mul _).symm


lemma Orientation.peeler (o : Orientation t S T) :
    Peeler (m.station U t.face) (e.lamp m) S T := by
  have b : Bisects (m.station U t.face) S T := o.bisects h.good rfl
  obtain ⟨_, vp, pos⟩ := (o.primed h).fluid
  refine ⟨?_, b.disjoint, b.cover, _, cal_slot h vp pos⟩
  exact (h.onTokens.and h.split).mono fun _ g => Graded.soloSlot g.1 g.2

theorem Orientation.fabric (o : Orientation t S T) :
    Fabric (m.station U t.face) (e.lamp m) S T :=
  ⟨o.peeler h, o.flip.peeler h, .of_forall fun i => ⟨(lamps_balanced h i).rich⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
