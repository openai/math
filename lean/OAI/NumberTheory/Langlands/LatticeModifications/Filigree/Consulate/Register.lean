module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Consulate
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.ClinicPlus

/-!
# CM engraving

Activation test for *mint* stamps: purely at fixed badges and for one yaw.
A simultaneous archive with these tests will later let us construct a
horizontal solver. This module transfers tested stamps to annual campaigns.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply PIT KH _root_.Filter
open scoped _root_.Topology

namespace Consulate

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} {Rows M : Type}

variable (s : Consulate S W Rows M)

/-- A common aperture candidate across all the indicated colors. -/
def Qualifies (r : Rows) (f : Face) (C : Set S.clock.Color) : Prop :=
  Belt (s.rise r) C ∧ (∀ c ∈ f, s.X c ∈ C)

def Invite (r : Rows) (b : ℚ) (A : Badges) : Prop :=
  s.Hot r A.face ∧ ∃ C, s.Qualifies r A.face C ∧
    (b : ℝ) ≤ (s.floor r).rate C * qty A

/-- Shared archive. -/
structure Bank (s : Consulate S W Rows M) where
  stamp (m : M × Lift) : B.Opals S W

variable {s} (p : s.Bank)


abbrev Bank.call (r : Rows) (m : M × Lift) : Ribbon (s.o r) S :=
  (p.stamp m).visit (s.turn r)

/-- Each invited donor redeems each mint's absolute stamp at fixed badges. -/
structure Engraved : Prop where
  receipt (r : Rows) {I : Type} {U : UFrame I} {A : Badges} {j : ℕ} {b : ℚ}
      {y} {T : I → Terrain (s.l r) y} {z : I → Badge → ℕ} :
    0 < b → A.slots = {j} →
    Terrain.On U A.face A z → (∀ c ∈ A, c.exp < 1) →
    s.Invite r b A → (∀ᶠ i in U.f, s.Branded r A.face (T i)) →
    (∀ᶠ i in U.f, Pinned (s.rise r) (T i) j) →
    ∀ m, let a := (s.coffer r).mint m
      Query.Pass U.f
        (fun i => Terrain.wax (s.o r) (T i) a.blot (a.onYear (T i) j) b (A.withZoom (z i)))
        (fun i => p.call r m b (A.withZoom (z i)))

variable {p}

variable {I : Type} {U : UFrame I} {d : Deck U}

/-- Enough conditions at an admitted archive bid to pass any Tier. -/
def Activated (s : Consulate S W Rows M)
    (U : UFrame I) (r : Rows) (b : ℚ) (w : I → Sigils)
    {y} (T : I → Terrain (s.l r) y) : Prop :=
  ∀ᶠ i in U.f, s.Invite r b (w i).forget ∧ s.Branded r (w i).forget.face (T i)

variable {r : Rows} {b q : ℚ} {f : Face} {j : ℕ} {w : I → Sigils}
  {y : ℕ → S.QuakeShape} {T : I → Terrain (s.l r) y}

lemma Engraved.years (e : Engraved p)
    (op : OpenYear d f q b w) (pos : 0 < b) (slots : f.slots = {j})
    (pins : ∀ᶠ i in U.f, Pinned (s.rise r) (T i) j)
    (act : s.Activated U r b w T) (m) :
    WaxYears d T (((s.coffer r).mint m).fleck T j) b
      (fun i => p.call r m b (w i)) := by
  filter_upwards [op.epic,d.epoch.eventually_iff.mp act,d.epoch.eventually_iff.mp pins] with i t a pins
  obtain ⟨A,z,t⟩ := t
  have h : ∀ᶠ n in (d.epoch.inn i).f,
      s.Invite r b A ∧ s.Branded r A.face (T n) := by
    filter_upwards [a,t.eqn] with n an en
    rwa [en,Badges.forget_withZoom] at an
  have sl := slots_badges t.on t.live pos slots
  have recp := e.receipt r pos sl ⟨le_rfl,t.on.flight⟩ t.mild h.exists.choose_spec.1
    (h.mono fun _ => And.right) pins m
  intro k
  filter_upwards [recp k,t.eqn] with n g eqn
  rw [eqn]; exact g

omit [VelocityKit]

lemma tint_mono {f'} {u : Terrain (s.l r) y} (sub : f' ⊆ f)
    (h : s.Branded r f u) :
    s.Branded r f' u :=
  ⟨fun c a => h.1 c (sub a),fun c a => h.2 c (sub a)⟩


lemma activated_of_host {C}
    (host : Host (s.rise r) U T f j C)
    (op : OpenYear d f ((s.floor r).rate C) b w)
    (tint : ∀ᶠ i in U.f, s.Branded r f (T i)) :
    s.Activated U r b w T := by
  apply d.epoch.eventually_iff.mpr
  filter_upwards [op.epic,d.epoch.eventually_iff.mp tint,
    d.epoch.eventually_iff.mp host.colors] with i t ti h
  obtain ⟨A,z,t⟩ := t
  filter_upwards [t.eqn,ti,h] with n en tn hn
  rw [en,Badges.forget_withZoom]
  have m := tint_mono t.on.face tn
  exact ⟨⟨m.1,C,⟨host.belt,fun c h => (m.2 c h).1 ▸ hn c (t.on.face h)⟩,
    qty_bound t.on t.live⟩,m⟩


/-- Rehearsal terrains for a showroom: light up any admitted
unary face at a donor even in larger rooms. -/
def Prints (s : Consulate S W Rows M) : Prop :=
  ∀ (r : Rows) (f : Face), f.Nonempty → s.Hot r f →
    ∃ u : Terrain (s.l r) (fun _ => (s.rise r).y ()), s.Branded r f u ∧
      (∀ j, Pinned (s.rise r) u j) ∧
      (∀ c, u.colors c ∈ s.X '' (f : Set Col)) ∧ ∀ F', Terrain.Fits F' u


end Consulate

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
