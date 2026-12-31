module
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Magazine
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Quill
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Album.Pump
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Paint

/-!
# One tick on a quilt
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

@[instance_reducible] def widen (U : UFrame I) (v : Viewer M)
    (ρ : Region M) (i : S ≤ C) : Yard U v ρ S ⥤ Yard U v ⊤ C :=
  Yard.widen (.of_forall fun _ => le_top) i

instance (i : S ≤ C) : (widen U v ρ i).Additive := by unfold widen; infer_instance

abbrev place (c : Yard U v ρ S) := slot M c.grain

variable {i : S ≤ C}

def Stock (p : Crop d r (widen U v ρ i)) (n : ℕ) (x : Post M) : Prop :=
  ∃ c, p.cell n c ∧ place c = x

def Tip (p : Crop d r (widen U v ρ i)) (w : Staff U v d polar.set)
    (n : ℕ) (x : Post M) : Prop :=
  (∃ j, j < n ∧ Stock p j x) ∨
    ∃ c : Yard U v ρ S, ∃ z, x = (place c).mul (w.tile z)

def Album.reps (a : Album U v) (stock : Post M → Prop) (X : Entries a.Hearts) : Prop :=
  ∃ x, stock x ∧ (a.page x).val = X

structure Camp (a : Album U v) (p : Crop d r (widen U v ρ i))
    (t : Staff U v d r.patch) (w : Staff U v d polar.set) (n : ℕ) where
  seat : Post M
  stake : a.Staked seat
  boost : Post M
  bank : Region M
  disj : ∀ᶠ i in U.f, Disjoint ((M.bench i).S.act (a.move i) ⊤) (bank i)
  perm : ∀ᶠ i in U.f, Nonempty (PktPerm (seat.mul boost i)
    (t.tile (r.spot d (n+1)) i))
  stub : Stub U v boost bank
  pays x : Tip p w n x ∨ Stock p n x → stub.Pays (x.mul seat)
  bound x : Tip p w n x → Clear U v (x.mul seat)
  play : League U (a.base seat) (a.reps (Stock p n)) (a.reps (Tip p w n))

lemma Album.fed (a : Album U v) {x y : Post M}
    (k : a.Staked y) (b : Clear U v (x.mul y)) :
    Fed U (a.base y) (a.page x).val := by
  obtain ⟨C,b⟩ := b
  refine ⟨C,?_⟩
  filter_upwards [k.funded,b] with i e h
  exact ((len _).iso (((a.s i).read _ e).app (x i))).le.trans h

variable {a : Album U v} {p : Crop d r (widen U v ρ i)}
variable {t : Staff U v d r.patch} {w : Staff U v d polar.set} {n : ℕ}

lemma Camp.spark [GenerationAPI] (c : Camp a p t w n) (h : a.Plays t)
    (free : ∀ x, p.cell n x → a.Free (place x)) :
    Nonempty (Match p (a.score t h) (a.notes ⊤ C)
      (a.leaf (quill U v ρ S) w) n) := by
  obtain ⟨s,k,e,g⟩ := a.pump c.stake (h _) c.stub c.disj c.perm
  have d : Compact U (a.base c.seat) (a.reps (Stock p n)) (a.reps (Tip p w n)) s := by
    refine ⟨c.play,?_,k,?_,?_⟩
    · rintro _ ⟨_,⟨x,f,rfl⟩,rfl⟩
      exact a.solid (free x f)
    · rintro _ ⟨_,b,rfl⟩
      exact g _ (c.pays _ (.inl b))
    · rintro _ ⟨_,b,rfl⟩
      exact g _ (c.pays _ (.inr b))
  refine ⟨_,_,_,_,d,e,?_,?_,?_⟩
  · rintro _ ⟨_,⟨x,f,rfl⟩,rfl⟩
    exact ⟨x,f,rfl⟩
  · intro j k x y
    have m : Tip p w n (place x) := .inl ⟨_,k,x,y,rfl⟩
    exact ⟨⟨_,m,rfl⟩,a.fed c.stake (c.bound _ m)⟩
  · intro x z
    exact ⟨_,.inr ⟨x,z,rfl⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
