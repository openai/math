module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.LamplightTracks
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City

/-!
# # Geometric fibre at a post
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open Ordnance AG Mint Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type}

structure Street (E : A.Edition σ) (r : Reed S) (N : Node R.k) where
  cells : Type 1
  val : cells → A.Cell r.layer
  win (i : cells) : Window N (E.q (val i))

namespace Street

variable {E : A.Edition σ} {r : Reed S} {N : Node R.k} (z : Street E r N)

/-- Geometric eventuality at the post (refining cells there). -/
def soon := comap z.val atTop

lemma above (X : A.Cell r.layer) : ∀ᶠ i in z.soon, X ≤ z.val i :=
  tendsto_comap.eventually (eventually_ge_atTop X)

lemma builds [ScanAPI R] (b : A.Body) (v : r.Valid) {s : Reed S}
    (f : r.Map s) (X : A.Cell s.layer) :
    ∀ᶠ i in z.soon, ∃ a : X.Arrow (z.val i), a.Tracks f := by
  obtain ⟨Y,a,ha,_⟩ := b.advance X f v
  filter_upwards [z.above Y] with i hi
  obtain ⟨d,hd⟩ := Cell.le_iff.mp hi
  exact ⟨a.trans d, ha.trans (.of_refl hd)⟩

structure Ready : Prop where
  reed : r.Valid
  nonempty : Nonempty z.cells
  ok (i) : E.ok (z.val i)
  has (i) {X : A.Cell r.layer} : (z.val i).Arrow X → X ∈ Set.range z.val

variable {z}

lemma Ready.soon (b : A.Body) (h : z.Ready) : z.soon.NeBot := by
  obtain ⟨i⟩ := h.nonempty
  let : Nonempty (A.Cell r.layer) := ⟨z.val i⟩
  let : IsDirectedOrder (A.Cell r.layer) := ⟨b.upper⟩
  apply comap_neBot
  intro s hs
  change ∀ᶠ X in atTop, X ∈ s at hs
  obtain ⟨X,hX,a,_⟩ := (hs.and (eventually_ge_atTop (z.val i))).exists
  obtain ⟨j,rfl⟩ := h.has i a
  exact ⟨j,hX⟩

end Street

variable {I : Type} [Preorder I]

structure Cabinet (E : A.Edition σ) (T : Node.Tower R.k I) where
  r : I → Reed S
  z (i) : Street E (r i) (T.obj i)
  down {i j} : i ≤ j → (r j).Map (r i)

namespace Cabinet

variable {E : A.Edition σ} {T : Node.Tower R.k I} (C : Cabinet E T)

@[instance_reducible] def city : City S σ T where
  cells i := (C.z i).cells
  q := fun x => E.q ((C.z _).val x)
  win := fun x => (C.z _).win x
  moves {i j} x y := { f | ∃ (h : i ≤ j) (a : ((C.z _).val x).Arrow ((C.z _).val y)),
    a.Tracks (C.down h) ∧ a.transplant = f }

abbrev Car {i j} (x : (C.z i).cells) (y : (C.z j).cells) :=
  ((C.z i).val x).Arrow ((C.z j).val y)

def move {i j} {x : (C.z i).cells} {y : (C.z j).cells} (h : i ≤ j) (a : C.Car x y)
    (ha : a.Tracks (C.down h)) : C.city.Move (a := i) (b := j) x y :=
  ⟨a.transplant,h,a,ha,rfl⟩

structure Ready : Prop where
  ready (i) : (C.z i).Ready
  has {i j} (h : i ≤ j) (x) {Y : A.Cell (C.r j).layer} :
    ((C.z i).val x).Arrow Y → Y ∈ Set.range (C.z j).val
  directed : IsDirectedOrder I
  refl (i) : (C.down (le_refl i)).f = (Reed.Map.refl _).f
  trans {i j k} (h : i ≤ j) (g : j ≤ k) :
    (C.down (h.trans g)).f = ((C.down g).trans (C.down h)).f
  along {i j} (h : i ≤ j) {x y} (a : C.Car (i := i) (j := j) x y) :
    a.Tracks (C.down h) →
      ((C.z i).win x).Along ((C.z j).win y) (T.step h) a.transplant

end Cabinet
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
