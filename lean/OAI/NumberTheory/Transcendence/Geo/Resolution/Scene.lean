module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Border
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Geom
import OAI.NumberTheory.Transcendence.Geo.Blowup.Proper
import OAI.NumberTheory.Transcendence.Geo.Blowup.Dim

/-!
# Scenes and steps

A scene is a smooth qc scheme over the ground field
equipped with a border, given by wall ideal sheaves.
A step between scenes is a blowup with a center suited
to the border, appending a new label.
It induces moves between places and preserves dimension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

structure Scene (k : Type) [Field k] [CharZero k] where
  X : Scheme.{0}
  π : X ⟶ Sp k
  [smooth : Smooth π]
  [compact : CompactSpace X]
  n : ℕ
  wall : ℕ → X.IdealSheafData
  past : ∀ x i, n ≤ i → (wall i).stalk x = ⊤
  clean : ∀ (x : X) (T : Finset ℕ),
    Clean (P := site (π.smoothAt x)) (T.sup fun i => (wall i).stalk x) T.card

attribute [instance] Scene.smooth Scene.compact

variable {X Y : Scene k} {A : Finset ℕ} {C : X.X.IdealSheafData}

namespace Scene

variable (X)

instance : IsLocallyNoetherian X.X :=
  LocallyOfFiniteType.isLocallyNoetherian X.π

def place (x : X.X) : Place k := site (X.π.smoothAt x)

def border (x : X.X) : Border (X.place x) :=
  ⟨X.n, fun i => (X.wall i).stalk x, X.past x, X.clean x⟩

def labels : Finset ℕ := Finset.range X.n

def DimLE (d : ℕ) : Prop := ∀ x, (X.place x).dim ≤ d

def Center (A : Finset ℕ) (C : X.X.IdealSheafData) : Prop :=
  ∀ x, (X.border x).Center A (C.stalk x)

/-- New wall sheaves after a blowup. -/
def newWall (A : Finset ℕ) (C : X.X.IdealSheafData) {Z : Scheme.{0}} (f : Z ⟶ X.X)
    (i : ℕ) : Z.IdealSheafData :=
  if i = X.n then C.comap f
  else if i ∈ A then ((X.wall i).comap f).quotBy (C.comap f)
  else (X.wall i).comap f

variable {X}

lemma smoothIdeal_of_neat
    (h : ∀ x, Neat (P := X.place x) (C.stalk x)) : X.π.SmoothIdeal C := by
  refine ⟨C.fg, fun x hx => ?_⟩
  obtain ⟨c,hc⟩ := h x
  obtain ⟨z,hz,e⟩ := hc ((mem_support_iff_stalk_ne_top _).mp hx)
  exact ⟨Fin c,inferInstance,z,hz,e.symm⟩

lemma Center.smoothIdeal (h : X.Center A C) : X.π.SmoothIdeal C :=
  smoothIdeal_of_neat fun x => (h x).neat

variable {Z : Scheme.{0}} {f : Z ⟶ X.X} {π : Z ⟶ Sp k}

def Center.move (h : X.Center A C)
    (b : C.IsBlowup f) (e : f ≫ X.π = π) [Smooth π] (z : Z) :
    Move (X.place (f z)) (site (π.smoothAt z)) :=
  blowMove _ _ e b (C.fg.fgAt _) (h (f z)).neat

lemma Center.wall (h : X.Center A C)
    (b : C.IsBlowup f) (e : f ≫ X.π = π) [Smooth π] (z : Z) (i : ℕ) :
    (X.newWall A C f i).stalk z =
      (X.border (f z)).after (h.move b e z) A i := by
  rw [newWall, Border.after, show (X.border _).n = X.n from rfl]
  split
  · exact stalk_comap ..
  split
  · rw [stalk_quotBy _ b.isCartier.fg, stalk_comap, stalk_comap]
    rfl
  · exact stalk_comap ..

end Scene

structure Step (X Y : Scene k) where
  C : X.X.IdealSheafData
  A : Finset ℕ
  center : X.Center A C
  f : Y.X ⟶ X.X
  over : f ≫ X.π = Y.π
  blow : C.IsBlowup f
  next : Y.n = X.n + 1
  walls : Y.wall = X.newWall A C f

lemma Scene.Center.step (h : X.Center A C) :
    ∃ Y, ∃ s : Step X Y, s.A = A ∧ s.C = C := by
  obtain ⟨Z,f,b⟩ := C.exists_isBlowup
  have := b.smooth h.smoothIdeal
  have := b.proper C.fg
  let move := h.move b rfl
  have wall (z : Z) : (fun i => ((X.newWall A C f i).stalk z :
      Ideal (site ((f ≫ X.π).smoothAt z)).A)) =
      (X.border (f z)).after (move z) A := funext (h.wall b rfl z)
  let Y : Scene k := {
    X := Z, π := f ≫ X.π
    compact := QuasiCompact.compactSpace_of_compactSpace f
    n := X.n + 1, wall := X.newWall A C f
    past := fun z i hi => (h.wall b rfl z i).trans (Border.after_past _ _ _ _ hi)
    clean := fun z T => by
      rw [wall]
      exact Border.after_clean (h (f z)) T }
  exact ⟨Y, ⟨C,A,h,f,rfl,b,rfl,rfl⟩, rfl,rfl⟩

lemma Scene.exists_dim (X : Scene k) : ∃ d, X.DimLE d :=
  let ⟨d,h⟩ := X.π.isLocallyConstant_rdim.range_finite.bddAbove
  ⟨d,fun x => h (Set.mem_range_self x)⟩

namespace Step

variable (s : Step X Y)

def move (y : Y.X) : Move (X.place (s.f y)) (Y.place y) :=
  s.center.move s.blow s.over y

lemma cross (y : Y.X) :
    Cross (X.border (s.f y)) (Y.border y) (s.move y) s.A :=
  ⟨s.center (s.f y), s.next,
    funext fun i => (congrArg (fun W : ℕ → Y.X.IdealSheafData => (W i).stalk y)
      s.walls).trans (s.center.wall s.blow s.over y i)⟩

instance (y : Y.X) : IsLocalHom (s.move y).φ :=
  inferInstanceAs (IsLocalHom (s.f.mapOs y))

include s

lemma labels : X.labels ⊆ Y.labels := by
  rw [Scene.labels, Scene.labels, s.next]
  exact Finset.range_mono (Nat.le_succ _)

lemma dim {d : ℕ} (h : X.DimLE d) : Y.DimLE d := by
  intro y
  change Y.π.rdim y ≤ d
  rw [← s.over, s.blow.rdim s.center.smoothIdeal y (X.π.smoothAt _)]
  exact h (s.f y)

end Step

end OAI.NumberTheory.Transcendence.Resolution
