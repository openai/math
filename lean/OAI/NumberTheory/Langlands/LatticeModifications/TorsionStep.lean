module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Rhythm
public import OAI.NumberTheory.Langlands.LatticeModifications.Dance
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Cost
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.AuxSpin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Lift

/-!
# Time signature
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter
open scoped Ac

variable [Serre.Available.{0}] [CanvasLaw] [CastLaw] [Flight.OrbitAPI]

namespace PIT.Playbill

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {B : Playbill M D ι}

def Pulse (B : Playbill M D ι) (v : Viewer M) : Prop :=
  ∀ {x} (a b : B.seeds.edge x x) (p : B.edict.Packet), B.roll.live x p →
    v.airMap B.edict.st (B.edgeMX b p) ≫ₐ v.airMap B.edict.st (B.edgeMX a p) =
      (air B.edict.st v.lamp).depth _ →
    ExactA (B.roll.stroke a p) (B.roll.stroke b p) ∧
      ExactA (B.roll.stroke b p) (B.roll.stroke a p)

theorem Pulse.beat [Finite ι] {v : Viewer M} (b : B.Pulse v)
    {L n} (t : B.Production L n) (l : ∀ᶠ i in B.edict.st.U.f, (v.lamp i).Good)
    (s : ∀ᶠ i in B.edict.st.U.f, (M.bench i).S.Bank (B.grove.hedge.region i))
    (e : B.grove.hedge.guard = Guard.any M) :
    B.Beat v L := by
  refine ⟨t.valid.chime,?_,?_⟩
  · intro x h support
    have z := (l.and (s.and support)).mono
      (fun _ hs => hs.1.tor_lift hs.2.1 hs.2.2)
    obtain ⟨f,z⟩ := B.edict.st.U.eventually_exists.mp z
    obtain ⟨g,z⟩ := B.edict.st.U.eventually_exists.mp z
    rw [eventually_and, eventually_and, eventually_and] at z
    obtain ⟨fS,gS,hR,p⟩ := z
    refine ⟨⟨f,?_,?_⟩,⟨g,?_,?_⟩,p,hR⟩
    · rw [t.station]
      exact fS
    · rw [e]
      exact .of_forall fun _ => trivial
    · rw [t.station]
      exact gS
    · rw [e]
      exact .of_forall fun _ => trivial
  · intro x a a' h p live
    apply b _ _ p live
    rw [Viewer.airMap, Viewer.airMap, ← Fuse.map_seq]
    exact (air _ _).map_congr (h.viewer l p)

end PIT.Playbill

open Supply Emission Wall

namespace Teller.Deposit

variable
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide w m) P}
    {b : x.Buttons} {j : ℕ → ℕ}

omit [Flight.OrbitAPI] in
theorem Fits.sparse [DayLaw] (h : D.Fits b j) (c) :
    (x.scene U F m).Tiny c :=
  h.age.choose_spec.polished.valid.tiny c

theorem Fits.chorus [DayLaw] [DepositLaw] (h : D.Fits b j)
    (p : D.paint.bill.Pulse (x.wide w m))
    (t : ((x.stage U).bill F m).Pulse (x.wide w m)) :
    D.Rhythm := by
  obtain ⟨_,a⟩ := h.age
  have s := a.scenery.regionSeed
  have l : ∀ᶠ i in U.f, ((x.wide w m).lamp i).Good :=
    .of_forall fun i => (h.aboard.full i).toGood
  exact
    { paid := p.beat h.served.polished.toProduction l s rfl
      bare := t.beat a.polished.toProduction l s rfl }

end Teller.Deposit
end OAI.NumberTheory.Langlands.LatticeModifications
