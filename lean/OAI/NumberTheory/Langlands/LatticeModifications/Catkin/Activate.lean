module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Summer
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Jubilee

/-!
## Activating contact richness via a crown warrant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Filter Wall Campaign FieldSetup

variable [GenericKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {N : LabelKit} {R : RateAtlas N}
  {f : Fleet R p} {l : S.Scope p}

variable [WarrantLaw.{0,0}] {c : Census}

lemma rich_patch (basic : c.Basic) (rad : c.Radiant) (vital : f.Vital.{0} l) :
    RichPatch f l := by
  intro I y U _ r A T valid L fit d δ a hv v width
  let g : Rise l A.slots :=
    ⟨fun i => y i, fun i => (valid.legal _ i.property).neutral⟩
  let G : g.Guard y A.slots := ⟨Equiv.refl _,fun _ => rfl⟩
  obtain ⟨D,k,hk,hz,_⟩ := Census.issue_rise basic (G.tags r.v0)
    (fun i => valid.standard _ i.property) (fun i => by
      left
      change (y i).Ordinary
      rw [a.shape _ (a.slots ▸ i.property)]
      exact fit.ordinary)
  obtain ⟨X,hX⟩ := k.nonempty
  obtain ⟨F,pass,m⟩ := rad.lens hk X hX G r.v0 r.s0 r.x ⊤ A hz
    (fun i => valid.legal _ i.property)
  have hot := (vital r T.D T.has v ⊤ valid hv).1 (by
    rw [funext width]; exact tendsto_const_nhds)
  have h : (k.lamp X _).Warrant r A v _ (G.watcher r.v) G.views _ :=
    ⟨rad.proper hk hz X,F,pass,hot.vital (G.sees _) m⟩
  exact (h.upper (Watcher.home ..)).rich


lemma activate [VelocityKit.{0}] [ShellAPI] [BT.AptAPI.{0}] [HaveTrajectory]
    (rig : f.Rigorous)
    (basic : c.Basic) (rad : c.Radiant) (vital : f.Vital.{0} l)
    (clarity : f.Clarity l) (price : f.PriceLaw)
    (echo : ∀ᶠ s in atTop, Echo f S s)
    (dry : Climatic l) :
    Law f l :=
  law ⟨rig,S.okLie,l.kinematics,l.detection,clarity⟩ (rich_patch basic rad vital) price echo dry

end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
