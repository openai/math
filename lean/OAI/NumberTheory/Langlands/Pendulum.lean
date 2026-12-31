module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Hearth

/-!
# The invisible clock

At any width in Gauss voice, a scalar depth on the chamber can be supplied
by a visible raw arrow on the ambient room. Probes specialize that arrow
exactly to their scalar depth. Thus a gear window computed over the room
can use this as native arrow in the mat and specialize with clock control.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac
open Coat Filter

section Meter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)] [Serre.Available.{0}]

/-- The scalar in an air induced by annual scalars. -/
def Bulk.meter (m : Bulk U C) (τ : ∀ i, Scale (C i)) : Scale m.plan.cat where
  app X := m.plan.map X X fun i => (τ i).app _
  natural := m.plan.natural (AF.id _) (AF.id _)
    (fun X => m.plan.map X X fun i => (τ i).app _) (fun X Y f => by
      rw [AF.id_map]
      erw [← ULPlan.map_seq, ← ULPlan.map_seq]
      exact congrArg _ (funext fun i => (τ i).natural (f i)))

end Meter

namespace Coat

section Film
variable {B : Bench} {H L : Heart} {e : B.Eye H}
  {d : Medium B.A} (v : Film e d L)

/-- A synchronized pair of clocks on a film: scalar has a visible lift
at every ambient room specializing to scalar. -/
def Film.Chimes (τ : Scale H.C) (τ' : Scale L.C) : Prop :=
  ∀ X, ∃ c : B.Arr X X, d.ok c ∧ e.map c = τ.app _ ∧ v.sp c = τ'.app _

end Film

variable {I : Type} {U : UFrame I} {H L : I → Heart}
  {m : Air U H} {n : Air U L} [Serre.Available.{0}]
  {B : I → Bench} {e : ∀ i, (B i).Eye (H i)}
  {G : Type} [AddCommGroup G] {R : ∀ i, Graded (B i).N G} {p : Paper R}
  {v : Reel e m p n}

theorem Reel.plays_meter
    {τ : ∀ i, Scale (H i).C} {τ' : ∀ i, Scale (L i).C}
    (h : ∀ᶠ i in U.f, (v.film i).Chimes (τ i) (τ' i)) (r : Strip e m) :
    v.Plays r r ((m.meter τ).app r.obj) ((n.meter τ').app (v.read r)) := by
  obtain ⟨c,ok,k,f⟩ := r.plays v r (fun i => (τ i).app _) (fun i => (τ' i).app _) (by
    filter_upwards [h] with i hi
    obtain ⟨c,ok,f,g⟩ := hi (r i).wire
    refine ⟨c,ok,g,?_⟩
    unfold Mount.Fits
    rw [f]
    exact scale_square _ _)
  refine ⟨c,ok,k,?_⟩
  rw [f]
  exact scale_square (n.meter τ') _

end Coat
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes}
variable {m : Actual B p} (t : Timbral m)
variable (v : t.Valid)
variable (a : Band (chart p)) (c : Cabin)
variable [QLinear B.N]
variable (r : ℝ)

def pendulum (X : (t.root a c).armor.B.N) : (t.root a c).armor.B.Arr X X :=
  (t.actor a c).op.W.scalar r X

lemma pendulum_ok (w : ℝ) (X) : (t.medium v a c w).ok (t.pendulum a c r X) := by
  intro z
  exact ((((v.valid a).holds c.V).ep_scalar z).op w r X).print

lemma pendulum_time (w : Height) (X) :
    ((t.root a c).armor.eye w).map (t.pendulum a c r X) = (t.clock a c w r).app _ :=
  rfl

variable {t v a c} {L : Lens}

lemma Probe.pendulum_sp (s : t.Probe v a c L) (w : Height) (X) :
    (s.film w).sp (t.pendulum a c r X) = (L.A.scalar w r).app _ :=
  spot_eq _ (s.scalar w r X)

lemma Probe.chimes (s : t.Probe v a c L) (w : Height) :
    (s.film w).Chimes (t.clock a c w r) (L.A.scalar w r) :=
  fun X => ⟨_, t.pendulum_ok v a c r w X, t.pendulum_time a c r w X,
    s.pendulum_sp r w X⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
