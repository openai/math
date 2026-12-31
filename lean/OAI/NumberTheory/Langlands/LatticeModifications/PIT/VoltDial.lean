module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof.Tying
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slider
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded

/-!
# Relay dials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory Probe

variable {I J D ι : Type} [AddCommGroup D]
  {M : Machine J} {σ : Type}

@[instance_reducible]
def Abacus.rebadge {E T : Type} [AddCommGroup E] [SmallCategory T]
    (a : Abacus M D T) (φ : D →+ E) :
    Abacus M E T :=
  ⟨a.stamp,a.ruler.reel,fun x => Entry.relabel φ (a.ruler.tag x)⟩

namespace Woof
variable {U : UFrame I} {H : I → Type} (w : Woof J U H)
  {f : σ → Forge M}

abbrev spoke (i : I) (f : σ → Forge M) (a : σ) := w.forge (f a) i

abbrev wheel (x : Forge.Wheel f) (i : I) : Forge.Wheel (w.spoke i f) :=
  fun a => w.capsule (x a) i

lemma Array.ok {e : Edict M D ι} {θ} {x : Forge.Wheel f}
    (h : Array e θ f x) : x.Ok e θ :=
  ⟨h.deploy,fun _ _ ne => h.disj.mono (fun _ j => j ne)⟩

variable [Finite σ]

lemma wheel_reel (x : Forge.Wheel f) (i : I) :
    (w.wheel x i).reel = x.reel.retake (w.toYear i) :=
  rfl

variable {θ : σ → ℚ →+ Entry J D}

section Lift
variable {E : Type} [AddCommGroup E] (i : I) (φ : D →+ E)

def rebadge : Entry J D →+ Entry (H i) E :=
  (Entry.relabel φ).comp
    { toFun := fun x => x.retake (w.toYear i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

lemma abacus_retake {η : σ → ℚ →+ Entry (H i) E}
    (x : Forge.Wheel f) (s : Stamp M)
    (e : ∀ a t, η a t = w.rebadge i φ (θ a t)) :
    ((Abacus.mk s (x.ruler θ)).retake (w.toYear i)).rebadge φ =
      Abacus.mk (s.retake (w.toYear i)) ((w.wheel x i).ruler η) := by
  suffices (fun l : Line ℚ (Forge.dims f) => w.rebadge i φ (Atlas.tag 0 θ l.level)) =
      fun l => Atlas.tag 0 η l.level from
    congrArg (fun t => Abacus.mk _ (Ruler.mk _ t)) this
  funext l
  let := Fintype.ofFinite σ
  simp only [Atlas.tag,zero_add,map_sum,e]

end Lift
end Woof

lemma Forge.Wheel.Ok.valid [Forge.DialLaw] [Finite σ]
    {B : Playbill M D ι} {f : σ → Forge M} {θ} {x : Forge.Wheel f}
    (h : x.Ok B.edict θ)
    (s : B.Setup) (b : B.edict.Basic) :
    (Abacus.mk B.stamp (x.ruler θ)).Valid B (B.edict.stencil 0 θ) 1 (.id _) :=
  let c := Forge.DialLaw.calibrated h b
  ⟨Abacus.permanent_placed s c.toRuns,c⟩

namespace Woof

theorem Net.abacus [Forge.DialLaw] [Finite σ]
    {U : UFrame I} {H Y κ : I → Type} [∀ i, AddCommGroup (Y i)]
    {w : Woof J U H}
    {B : Playbill M D ι} {C : (i : I) → Playbill (w.machine M i) (Y i) (κ i)}
    {θ : σ → ℚ →+ Entry J D} {f : σ → Forge M}
    {η : (i : I) → σ → ℚ →+ Entry (H i) (Y i)}
    {φ : (i : I) → D →+ Y i}
    (n : w.Net B.edict (fun i => (C i).edict))
    (h : ∀ a, w.Ties B.edict (fun i => (C i).edict) (θ a) (fun i => η i a) (f a))
    (s : B.Setup) (b : B.edict.Basic)
    (g : ∀ᶠ i in U.f, (C i).Setup ∧ (C i).edict.Basic ∧
      B.stamp.retake (w.toYear i) = (C i).stamp ∧
      ∀ a t, η i a t = w.rebadge i (φ i) (θ a t)) :
    ∃ A : Abacus M D (Line ℚ (Forge.dims f)), A.stamp = B.stamp ∧
      (∀ l, A.ruler.tag l = Atlas.tag 0 θ l.level) ∧
      A.Valid B (B.edict.stencil 0 θ) 1 (.id _) ∧
      ∀ᶠ i in U.f, ((A.retake (w.toYear i)).rebadge (φ i)).Valid (C i)
        ((C i).edict.stencil 0 (η i)) 1 (.id _) := by
  obtain ⟨x,u,v⟩ := n.array h
  refine ⟨_,rfl,fun _ => rfl,u.ok.valid s b,?_⟩
  filter_upwards [g,v] with i p q
  rw [w.abacus_retake i _ _ _ p.2.2.2,p.2.2.1]
  exact q.ok.valid p.1 p.2.1

end Woof
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
