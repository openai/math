module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Peeler
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Estate
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.TandemProduct

/-!
# Geometry consequences of Tide.Ready
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open Emission PIT Stereo Supply
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {x : Years K S} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}

theorem Primed.staff {F} (a : Primed U p s F m) : Hold.Staffed x U m F :=
  ⟨_, _, a.age⟩

namespace Ready

variable (a : Ready U p s t m)
include a

theorem sep : Disjoint ({t.x} : Finset ℕ) {t.y} := by simp [a.good.ne]

/- Slot projection of a station isn't literally the unary station
(the 'starts' field can differ). We package only what we need;
compare Sponge.Restarts. -/
omit a in
private lemma transfer {F G : Face} {T : Finset ℕ} (e : G.onSlots T = F) :
    (∀ v, Calories (m.station U F) (x.lamp m) v →
      Calories ((m.station U G).onSlots T) (x.lamp m) v) ∧
    (∀ {w} {b : Batch (x.machine m).N}, Swarm (m.station U F) w b →
      Swarm ((m.station U G).onSlots T) w b) := by
  subst F
  constructor
  · intro v c
    refine ⟨c.pad,c.scale,c.pos, ?_⟩
    intro _ _ mark _ h white valid
    obtain ⟨⟨y, ⟨A,B,C,D⟩,E⟩, H, K⟩ := h
    exact c.iff ⟨⟨y, ⟨A,B,C,D⟩,E⟩, H, K⟩ white valid
  · rintro w b ⟨⟨⟨y, ⟨A,B,C,D⟩,E⟩, H, K⟩, g, h⟩
    exact ⟨⟨⟨y, ⟨A,B,C,D⟩,E⟩, H, K⟩, g, h⟩

theorem soloSlot : (x.machine m).SoloSlot U :=
  (a.onTokens.and a.split).mono fun _ b => Graded.soloSlot b.1 b.2

theorem estate : Hold.Estate x U m t.fx t.fy t.face where
  left := a.l.staff
  right := a.r.staff
  total := a.xy.staff
  graft := ⟨by rw [a.good.left,a.good.right]; exact a.sep, rfl⟩
  solo := a.soloSlot

theorem leftPeeler :
    Peeler (m.station U t.face) (x.lamp m) {t.x} {t.y} where
  solo := a.soloSlot
  sep := a.sep
  cover := by
    change t.face.slots ⊆ _
    simp [a.good.slots]
  cal := by
    obtain ⟨v,c,-⟩ := a.l.calories
    exact ⟨v,(transfer a.good.fx).1 v c⟩

theorem rightPeeler :
    Peeler (m.station U t.face) (x.lamp m) {t.y} {t.x} where
  solo := a.soloSlot
  sep := a.sep.symm
  cover := by rw [Finset.union_comm]; exact a.leftPeeler.cover
  cal := by
    obtain ⟨v,c,-⟩ := a.r.calories
    exact ⟨v,(transfer a.good.fy).1 v c⟩

theorem swarmL {u} {A : Batch (x.machine m).N} :
    Swarm (m.station U t.fx) u A →
      Swarm ((m.station U t.face).onSlots {t.x}) u A :=
  (transfer a.good.fx).2

theorem swarmR {u} {A : Batch (x.machine m).N} :
    Swarm (m.station U t.fy) u A →
      Swarm ((m.station U t.face).onSlots {t.y}) u A :=
  (transfer a.good.fy).2

variable {u v : Qty} {A B : Batch (x.machine m).N}

theorem staysL (h : Swarm (m.station U t.fx) u A) : A.Stays U {t.x} := by
  replace h := a.swarmL h
  exact h.toShoal.staysSlots

theorem staysR (h : Swarm (m.station U t.fy) v B) : B.Stays U {t.y} := by
  replace h := a.swarmR h
  exact h.toShoal.staysSlots

theorem mulSwarm (l : Swarm (m.station U t.fx) u A) (r : Swarm (m.station U t.fy) v B) :
    Tandem (m.station U t.face) (x.lamp m) {t.x} {t.y} (u+v) (A.mul B) :=
  a.leftPeeler.mul a.rightPeeler (a.swarmL l) (a.swarmR r)

end Ready

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
