module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainWax
import OAI.NumberTheory.Langlands.LatticeModifications.PointFull
import OAI.NumberTheory.Langlands.LatticeModifications.Sense

/-!
# Automatic choice of the point stamp

`Terrain.signet`: makes a year-local choice of a point stamp.
Over any era with a redeemable lease, it works. We also expose the
countable-test criterion for any cut to solve this task.
Likewise for a mission. Simultaneous campaigns in `Notary.Stamper`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Terrain Filter Query

variable {I : Type} [GenericKit.{0}]

namespace Lease

variable {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type} {c : Capsule C sites} (L : Lease c) (U : UFrame I) (u : ℝ)

/-- Strong receipt on the lease. -/
def Redeems (x : ∀ i, Sb (gen _ (c.bundle i))) : Prop :=
  L.job.JetCert U u x ∧ L.job.Strong U u x

structure Redeemable : Prop where
  pos : 0 < u
  full : L.job.Full U u
  exists_redeems : ∃ x, L.Redeems U u x

variable {L U u} {x : ∀ i, Sb (gen _ (c.bundle i))}

lemma Settled.redeemable [Serre.Available.{0}] [U.CI] {hc : c.Valid U} {a}
    (s : L.Settled hc a) (hu : u ∈ Set.Ioo 0 a) :
    L.Redeemable U u :=
  ⟨hu.1, s.full hu, s.witness hu⟩

lemma Redeemable.redeems_iff (h : L.Redeemable U u) :
    L.Redeems U u x ↔ L.job.Strong U u x ∧ L.job.Small U u x 0 := by
  obtain ⟨_,y⟩ := h.exists_redeems
  exact ⟨fun p => ⟨p.2,p.1.small (L.positive U)⟩,
    fun p => ⟨y.1.recover p.1.deep p.2 h.pos (L.positive U) h.full, p.1⟩⟩

lemma Redeemable.redeems_inf (h : L.Redeemable U u)
    (p : L.Redeems U u x) {y} (q : L.job.Strong U u y) :
    L.Redeems U u (x ⊓ y) :=
  h.redeems_iff.mpr ⟨p.2.inf q (L.positive U) h.pos,
    (h.redeems_iff.mp p).2.mono (.of_forall fun _ => inf_le_left)⟩

end Lease


variable {U : UFrame I} {A : Badges} {z : I → Badge → ℕ}

def Sigils.serial (w : Sigils) : ℕ :=
  w.sup fun e => ⌊(Supply.zoomMicro e.2).M⌋₊

omit [GenericKit] in
lemma Flight.serial (h : Flight U A Badge.chip (fun i => (lens (z i)).micro))
    (p : A.Nonempty) :
    Tendsto (fun i => (A.withZoom (z i)).serial) U.f atTop := by
  obtain ⟨b,hb⟩ := p
  apply tendsto_atTop_mono _ (tendsto_nat_floor_atTop.comp (h.big b hb))
  exact fun i => Finset.le_sup (f := fun e : Badge × ℕ => ⌊(Supply.zoomMicro e.2).M⌋₊)
    (b := (b,z i b)) (Badges.mem_withZoom.mpr ⟨hb,rfl⟩)

variable {B : Backdrop} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [VelocityKit.{0}]

namespace Terrain

variable (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {j : ℕ}

def signet (t : Terrain l y) (b : Blot S) (c : Needle t j)
    (u : ℝ) (w : Sigils) : o.Cuts S w :=
  pick (wax o t b c u w) w.serial

variable {o} {T : I → Terrain l y} {t : Terrain l y}
  {f : Fleck (fun i => (T i).venue) j} {u : ℝ}

lemma pass_wax
    (h : (lease o T t z A f).Redeemable U u) (x) :
    Pass U.f (fun i => wax o (T i) f.blot (f.center i) u (A.withZoom (z i))) x ↔
      (lease o T t z A f).Redeems U u x :=
  (wax_pass_iff ..).trans h.redeems_iff.symm

lemma signet_redeems
    (h : (lease o T t z A f).Redeemable U u) (ne : A.Nonempty)
    (v : Flight U A Badge.chip (fun i => (lens (z i)).micro)) :
    (lease o T t z A f).Redeems U u
      (fun i => signet o (T i) f.blot (f.center i) u (A.withZoom (z i))) := by
  obtain ⟨_,p⟩ := h.exists_redeems
  exact (pass_wax h _).mp (((pass_wax h _).mpr p).possible.pass (v.serial ne))

end Terrain

namespace Mission.Run

variable {T : I → WireSys B.N}
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {j : ℕ}
  {r : Run T o l y} {t : Terrain l y} {f : r.Fleck j} {u : ℝ}

/-- Year-test success over the mission run. Independent of limiting terrain. -/
def Redeems (r : Run T o l y) (U : UFrame I) (z : I → Badge → ℕ)
    (A : Badges) (f : r.Fleck j) (u : ℝ)
    (x : ∀ i, B.Cuts S (T i) (A.withZoom (z i))) : Prop :=
  Pass U.f (fun i => (r i).wax f.blot (fun k => f.center ⟨i,k⟩) u (A.withZoom (z i))) x

lemma redeems_iff (p : r.Live U t z A)
    (h : (r.lease t z A f).Redeemable (r.during U) u)
    {x : ∀ i, B.Cuts S (T i) (A.withZoom (z i))} {q} (hx : r.Takes U x q) :
    r.Redeems U z A f u x ↔ (r.lease t z A f).Redeems (r.during U) u q := by
  let s := p.session f h.pos
  simp_rw [Redeems, ← request_eq r t z A f]
  erw [h.redeems_iff, s.pass_iff]
  exact and_congr (s.strong_iff hx) (s.small_iff hx)

end Mission.Run
end OAI.NumberTheory.Langlands.LatticeModifications
