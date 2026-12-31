module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Camp
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Palette
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Album.Buckle

/-!
# Collecting the ignition data on a weighted album
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac
-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

open DG Probe

variable {ι : Type} {d : ι → ℕ} {m : ℤ} {r : Run ι m}
variable {S C : Grain M.N → Prop} {ρ : Region M}

def inputs (ρ : Region M) (S : Grain M.N → Prop) (w : Staff U v d polar.set) :
    Yard U v ρ S × Option (Pole d) → Post M
  | (c, none) => place c
  | (c, some z) => (place c).mul (w.tile z)

variable {β : Type} (w : Staff U v d polar.set) (y : β → Post M)

/-- Fund monthly tests on every input if each pairing has bounded charge. -/
lemma allocate [U.CI] [Countable β] [Countable (Yard U v ρ S)] [Finite ι]
    [Console.BudgetLaw] [ZoomKit] (m : Gust M)
    (h : ∀ i, Console.Live (v.lamp i).eye)
    (bound : ∀ z j, Clear U v ((inputs ρ S w z).mul (y j))) :
    ∃ a : Album U v, a.move = m ∧ a.Tight (inputs ρ S w) y := by
  have : Countable (Pole d) :=
    Function.Injective.countable (f := fun x => x.level) (by
      rintro ⟨_⟩ ⟨_⟩ h
      congr; ext : 2; exact h)
  obtain ⟨s,k⟩ := Console.BudgetLaw.allocate U M.R h (inputs ρ S w) y (by
    intro z j
    obtain ⟨C,k⟩ := bound z j
    refine ⟨C,k.mono fun i e => ?_⟩
    rw [← one_mul ((M.bench i).rank _), ← (h i).scale, ← (v.lamp i).eye.len_eval]
    exact e)
  exact ⟨⟨s,m,fun i => (transom (h i)).some⟩,rfl,k⟩

variable {w y} {i : S ≤ C}
variable [Db.Law]
variable (a : Album U v) (p : Crop d r (widen U v ρ i))

variable (L : Yard U v ⊤ C ⥤ SubLine d r.patch ⥤ (vista U v).Obj)
variable (J : Yard U v ρ S ⥤ SubLine d r.patch ⥤ Pole d ⥤ (vista U v).Obj)

def Sounding (w : Staff U v d polar.set) (c z : Post M) : Prop :=
  ∃ G, Nonempty (Echo w c z G) ∧ Long G

set_option backward.isDefEq.respectTransparency.types false in
structure Catalog
    (t : Staff U v d r.patch) (w : Staff U v d polar.set)
    (y : β → Post M) where
  tight : a.Tight (inputs ρ S w) y
  plays : a.Plays t
  free n c : p.cell n c → a.Free (place c)
  order n c : p.cell n c → ∀ c',
    ((∃ j, j < n ∧ p.cell j c') ∨ ∃ x, (widen U v ρ i).obj x = c') →
      c.Forward c'
  solo : Solo (quill U v ⊤ C) t L a.move p.good
  joint : Pair (quill U v ρ S) t w J a.move
  sounding (c : Yard U v ρ S) j : Sounding w (place c) (y j)
  bank : Region M
  disj : ∀ᶠ i in U.f, Disjoint (ρ i) (bank i)
  stub : Stub U v (w.tile (central d)) bank
  pays (c : Yard U v ρ S) j : stub.Pays ((place c).mul (y j))
  camp n : r.Hot n → Nonempty (Camp a p t w n)

variable {a p L J} {t : Staff U v d r.patch}
variable [RoofLaw] [BUP.Law] [U.CI]

lemma Catalog.magazine [RegionAPI] [Finite ι] [GenerationAPI]
    (c : Catalog a p L J t w y) : Nonempty (Magazine a.Hearts p L J) := by
  let l := quill U v ρ S
  have xs (x) (z) : (l.tile x).mul (w.tile z) ∈ Set.range (inputs ρ S w) :=
    ⟨(x,some z),rfl⟩
  exact ⟨{
    X := a.notes ⊤ C
    solid := fun n x h => a.solid (c.free n x h)
    order := fun n x h y k => a.notes_bij (c.free n x h) (c.order n x h y k)
    τ := a.score t c.plays
    solo := c.solo.dawn c.plays
    leaf := a.leaf l w
    linear _ := inferInstance
    light := a.lit c.tight l w xs
    long x := a.wide c.tight l w xs x fun j =>
      let ⟨_,⟨e⟩,h⟩ := c.sounding x j
      h.iso (e.cast (l := l) (c := x) (c.tight.staked j)).symm
    pin := a.buckle c.tight l w xs _ c.stub (fun x => ⟨(x,none),rfl⟩)
      c.disj (fun f => quill_banked f) c.pays
    joint := c.joint.joint c.plays
    matches_n := fun n h => (c.camp n h).some.spark c.plays (c.free n)
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
