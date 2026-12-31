module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Weave

/-!
# Assembly of peak probes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Crewed Space
variable {T : Trait S} {f : Fan S}

namespace Fan.Kit

/-- Contributions required from the animator-probe argument:
aloft lifts have the action and shake, and probes give test links. -/
structure ActionGoals (K : f.Kit) (T : Trait S) (N : Precision S) : Prop
    extends K.Works T N where
  realizes {O h} : O.Valid → ∀ Y, (K O h).Aloft Y →
    ∃ P : Needle O h T f, P.lift = Y ∧ P.Spun ∧ P.sil.Cooled ∧
      P.Resilient N ∧ K.Tested P

/-- Combined target properties of a needle. -/
structure Whole (K : f.Kit) (N : Precision S)
    {O : Layer S} {h : 0 < (O.level:ℕ∞)} (P : Needle O h T f) : Prop where
  takes : K.Takes P
  spun : P.Spun
  tested : K.Tested P
  resilient : P.Resilient N
  sound : P.Sound N

structure Spire (K : f.Kit) (T : Trait S) (N : Precision S) : Prop
    extends K.Works T N where
  realizes {O h} : O.Valid → ∀ Y, (K O h).Aloft Y →
    ∃ P : Needle O h T f, P.lift = Y ∧ K.Whole N P

variable [ChartedAPI R.k] [TerrainAPI S] [LandAPI S] [FloatAPI R.toGround] [ClimateAPI S]

lemma spire {N : Precision S} {K K' : f.Kit} (a : K.ActionGoals T N)
    (b : K'.RadialGoals T N) :
    (K.mix K').Spire T N where
  toWorks := a.toWorks.mix b.toWorks
  realizes {O h} v Y t := by
    obtain ⟨t₁, t₂⟩ := (aloft_mix ..).mp t
    obtain ⟨P, rfl, s, k, r, hP⟩ := a.realizes v Y t₁
    have H : P.lift.Noble := t.toNoble
    have c := P.sil.climate k H.toClean v
    obtain ⟨h', rd, rl⟩ := b.radial P v c t₂
    refine ⟨P, rfl, t, s, hP.mix h', r, ?_⟩
    refine
      { layer := v
        charted := H.charted
        normal := H.normal
        proper := H.proper
        iso := ?_
        dense := ?_
        ample := ?_
        fixed := s.fixed
        aero := s.aero
        special := fun a x g e => k a ⟨x, e⟩ g
        shake := ⟨r.shake.choose⟩
        rounded := rd
        radial := rl }
    · have := H.iso
      rw [f.base_nz] at this
      exact this
    · have h : Dense P.farm.job.nz := H.dense
      rwa [P.sil.nz] at h
    · obtain ⟨L, hL⟩ := H.ample
      obtain ⟨V, e, -⟩ := c.vertical L
      exact ⟨V, by rw [e]; exact hL⟩

end Fan.Kit

class AeroKitAPI (S : Shape R) : Prop where
  kit (T : Trait S) (N : Precision S) (f : Fan S) : ∃ K : f.Kit, K.ActionGoals T N

class SpireAPI (S : Shape R) : Prop where
  kit (T : Trait S) (N : Precision S) (f : Fan S) : ∃ K : f.Kit, K.Spire T N

lemma spireAPI [ChartedAPI R.k] [TerrainAPI S] [LandAPI S] [FloatAPI R.toGround]
    [ClimateAPI S] [RadialAPI S] [AeroKitAPI S] : SpireAPI S where
  kit T N f := by
    obtain ⟨_, a⟩ := AeroKitAPI.kit T N f
    obtain ⟨_, b⟩ := RadialAPI.kit T N f
    exact ⟨_, Fan.Kit.spire a b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
