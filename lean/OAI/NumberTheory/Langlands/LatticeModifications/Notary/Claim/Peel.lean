module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Yellow
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.PointHinge
import OAI.NumberTheory.Langlands.LatticeModifications.Batch.Tasting

/-!
# Deleting to solve a single horizontal wax problem

Can use approximate sensors on enlarged words.
No capture or payment required as input to this step.
Uses the same duet descent as in `Firing`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim

open Terrain Query Batch _root_.Filter

variable {B : Backdrop} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {T : I → WireSys B.N}
  (p : Claim S T) (U : UFrame I) (z : I → Badge → ℕ) (A : Badges)

@[expose] public def Sensor (η : ℝ) : Prop :=
  ∃ x, (p.session z A).strong U x ∧ (p.session z A).small U x η

@[expose] public def Melt : Prop :=
  Query.Possible U.f (fun i => p.notices i (A.withZoom (z i)))

lemma request_eq (i) :
    (p.session z A).request i = p.notices i (A.withZoom (z i)) :=
  Mission.Run.request_eq ..

variable {p U z A}

public lemma melt_of_sensor (live : p.run.Live U p.limit z A) (pos : 0 < p.u)
    (h : ∀ η > 0, p.Sensor U z A η) : p.Melt U z A := by
  simp only [Melt, ← request_eq]
  intro n
  obtain ⟨η,hη,h'⟩ := exists_between (toll_pos n)
  obtain ⟨x,b,s⟩ := h η hη
  have : ∀ᶠ i in U.f, ∀ j : Fin n, (p.session z A).request i j (x i) :=
    eventually_all.mpr fun j =>
      (live.session _ pos).accept b s (h'.trans_le (toll_anti j.2.le))
  exact this.mono fun _ g => ⟨_,fun _ hn => g ⟨_,hn⟩⟩

public lemma Melt.sensor [U.CI] (h : p.Melt U z A)
    (live : p.run.Live U p.limit z A) (pos : 0 < p.u) : p.Sensor U z A 0 := by
  simp only [Melt, ← request_eq] at h
  obtain ⟨_,d⟩ := UFrame.CI.exists_tendsto (U := U)
  exact ⟨_,(live.session _ pos).pass_iff.mp (h.pass d)⟩

variable [Serre.Available.{0}] [∀ i, (T i).Attained]
  {D : Daylight S} {W : Badges} {η θ : ℝ}
  (b : p.o.Bright p.l D) (g : p.Glow D U z A) (live : p.run.Live U p.limit z W)
  (sub : A ⊆ W) (slots : W.slots = {p.j}) (fast : ∃ a ∈ A, Terrain.Fastest U z W a)

include b g live sub slots fast

public lemma peelSensor (room : η < θ) (s : p.Sensor U z W η) :
    p.Sensor U z A θ := by
  have := g.ci
  have := (p.run.down U).ci
  obtain ⟨_,m,h⟩ := g.dawn
  obtain ⟨_,ha,fast⟩ := fast
  let t : Tray T (fun i => B.limb S (z i) A) (fun i => B.limb S (z i) W) :=
    ⟨p.o,fun i => (p.run i).I,fun i => (p.run i).U,fun i => (p.run i).crossing,
      (p.lease z A).job,(p.lease z W).job,p.u⟩
  have r : t.Ready U (fun i => B.hinge S (z i) sub) :=
    ⟨h.1,g.works,(Point.Beacon.bright_const_iff.mpr b _).dressed m sub
      (slots.trans m.slots.symm) ⟨_,ha,fast.reindex (p.run.down U)⟩ live.valid,
      (g.live.session p.fleck h.1).budget⟩
  obtain ⟨_,a,d⟩ := s
  obtain ⟨_,a',d',_⟩ := r.duet r b.projects room a d a
  exact ⟨_,a',d'⟩

public lemma peel (m : p.Melt U z W) : p.Melt U z A := by
  have := g.ci
  obtain ⟨_,_,h⟩ := g.dawn
  exact melt_of_sensor g.live h.1 fun _ pos =>
    peelSensor b g live sub slots fast pos (m.sensor live h.1)

end OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim
