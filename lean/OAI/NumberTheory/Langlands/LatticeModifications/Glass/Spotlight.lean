module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pavilion

/-!
# Opening a theater
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Role Crystal
variable {v : Viewport U}

namespace Hall
variable {k : ℕ} {N : Plinth r.v k} {z : Dance S}

structure Admits (h : Hall N v z) (a : Badge) : Prop where
  spot : a ∈ h.actors.atSlot k
  rate : ∃ A, Tempo r U N A a

end Hall

namespace Theater

variable {N : Stand r.v Z} (h : Theater N v)

def leads : Cast Z where
  lead k := (h.hall k).lead
  slot k := (Badges.mem_atSlot.mp (h.hall k).stand.fast.1).2

def Admits (c : Cast Z) := ∀ k, (h.hall k).Admits (c.lead k)

variable {X Y : Role U r} {c : Cast Z}

lemma admits (inside : h.In X) (d : X.Dress N c) : h.Admits c :=
  fun k => ⟨Badges.mem_atSlot.mpr ⟨inside k (d.casts.mem k), c.slot _⟩, _, d.pace k⟩

lemma In.mono {h : Theater N v} (inside : h.In X) (sub : Y.A ⊆ X.A) : h.In Y :=
  fun k => sub.trans (inside k)

end Theater

lemma Cast.eq {c d : Cast Z} (e : ∀ k, c.lead k = d.lead k) : c = d := by
  cases c
  cases d
  rename_i a _ b _
  obtain rfl : a = b := funext e
  rfl

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

/-- Theater with prescribed live steps. -/
lemma open_theater [U.CI] [HasStucco.{u} S]
    [Serre.Available.{u}] [VelocityKit.{0}] (pier : Pier.{u} f l)
    {X : Role U r} {N : Stand r.v Z} {c : Cast Z} (d : X.Dress N c)
    (v : Viewport U)
    {z : Depth S Z} {η : Z → ℝ}
    (clear : ∀ k, CanRise (N.atSlot k).cone (Function.curry z k) (η k)) :
    ∃ h : Theater N v, h.z = z ∧ h.step = η ∧ h.leads = c ∧ h.Running f ∧ h.In X := by
  have one (k : Z) : ∃ h : Hall (N.atSlot k) v (Function.curry z k),
      h.lead = c.lead k ∧ Live f U (N.atSlot k) v.width (Function.curry z k) (η k) h.grille ∧
      X.A ⊆ h.actors := by
    obtain ⟨grille, live⟩ := get_live (pier.studio U r) (d.good k) (.of_forall v.width_pos) (clear k)
    obtain ⟨stand⟩ := get_kiosk pier.ahead X.valid (d.good k) (d.casts k)
      (.of_forall v.width_pos) (clear k).center live.root
    obtain ⟨tier, low⟩ := stand.tier
    exact ⟨⟨_, _, _, stand, tier, low⟩, rfl, live, fun _ => id⟩

  choose hall lead run sub using one
  exact ⟨⟨z, η, clear, hall⟩, rfl, rfl, Cast.eq lead, run, sub⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
