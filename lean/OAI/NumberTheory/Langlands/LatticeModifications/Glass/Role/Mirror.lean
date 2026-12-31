module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Actor
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossTrack

/-!
# A mirror for each lane
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Plinth Station

variable {X : Role U r} {b : Audio f C P v}
  {G : N.Grille} {z : Dance S} {w : I → Dance S} {s : Tint} {j : ArchFiber S I}
  {B E H T : ℝ}

abbrev Vox (X : Role U r) (b : Audio f C P v) := (X.aerial b).Frames v

variable [Serre.Available.{u}]

/-- Keep through-fee representatives for this slot and lane.
Used for per-sticker recording of earnings. -/
structure Mirror (X : Role U r) (b : Audio f C P v)
    (N : Plinth r.v k) (z : Dance S) where
  pane (s : Tint) (h : ℝ) : X.Vox b
  shows (s h) : ((X.aerial b).sound v).Shows (pane s h) (X.mark b N s z h)
  covers (s h) : X.snug b s (pane s h) (N.jobs r X.A v.width z) h
  rated (s h) : 0 ≤ h → ∃ r, (X.aerial b).Rated v h r (pane s h)

lemma mirror [U.CI] (hk : k ∈ X.A.slots) (g : X.Rich b N.stand) (hz : z ∈ N.cone) :
    Nonempty (Mirror X b N z) := by
  have work (s : Tint) (h : ℝ) :
      ∃ x : X.Vox b, ((X.aerial b).sound v).Shows x (X.mark b N s z h) ∧
        X.snug b s x (N.jobs r X.A v.width z) h ∧
        (0 ≤ h → ∃ r, (X.aerial b).Rated v h r x) := by
    by_cases hh : 0 ≤ h
    · obtain ⟨_, _, rx, ex, px⟩ := Capsule.Supplied.snug
        (hc := X.play_valid b s) (a := X.mark b N s z h)
        (s := N.jobs r X.A v.width z) hh
        ((g.track (solo_wing hz) s).film hh le_rfl)
        (mark_sold hk g hz s h).covers
      exact ⟨_, ex, px, fun _ => ⟨_, rx⟩⟩
    · obtain ⟨_, ex, px⟩ := snug_mark hk g hz s h
      exact ⟨_, ex, px, fun hp => (hh hp).elim⟩
  choose x ex px rx using work
  exact ⟨⟨x, ex, px, rx⟩⟩

def Mirror.Seen (M : Mirror X b N z) (s : Tint) (h : ℝ)
    (i) (m : Pass N i) (x : X.Tile b i) (ε : ℝ) :=
  m.rooted v.width z → m.real →
    gap x (M.pane s h i) ≤ ε * (v.width i * X.buck b i)

lemma Earns.seen {e : Plays X.A k} {h n ray} {x : X.Tag b N}
    (hx : Earns e s h n ray x) (rp : 0 ≤ ray) (M : Mirror X b N z)
    {ε : ℝ} (he : 0 < ε) :
    On N U n fun i m => M.Seen s h i m (x i m) ε := by
  obtain ⟨δ, hd, use⟩ := hx ε he
  have a := X.factor_pos s
  filter_upwards [use, M.covers s h _ (div_pos hd a)] with i u c m hm root real
  refine (u m hm).gap ?_
  intro x hx
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
  obtain ⟨mp, d, cube, rfl⟩ := Set.mem_iUnion.mp hp
  have t := c _ (Pass.job e root real (m.anti (rp i) mp) cube)
  refine t.trans (le_of_eq ?_)
  rw [X.mass_eq, ← cent]
  field_simp

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
