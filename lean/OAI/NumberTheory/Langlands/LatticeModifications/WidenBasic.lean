module

public import OAI.NumberTheory.Langlands.LatticeModificationsSceneBasic
public import OAI.NumberTheory.Langlands.TriCat.Cuff

/-!
# Interval widening on a generator system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG TriCat

variable {ι : Type} {L : Lab ι} {G : Graph}

namespace Widen

variable {D : DGCat.{0}} [Stable D] {X Y : G.Rep D.Obj}

/-- Componentwise cuff from graph loops (allowed to vary independently). -/
def Pinned (q : X ⟶ Y) : Prop :=
  ∀ i, ∃ e : G.edge i i, Cuff (C := D.triCat) (X.map e) (q.app i)

/-- Componentwise composites of cuffs. -/
def Banding (q : X ⟶ Y) : Prop :=
  ∀ i, CuffChain (C := D.triCat) (q.app i)

def Banded (X Y : G.Rep D.Obj) : Prop := ∃ q : X ⟶ Y, Banding q

def pin (X Y : G.Rep D.Obj) : X ⟶ Y :=
  letI : Nonempty (X ⟶ Y) := ⟨⟨fun _ => 0, fun _ => by simp⟩⟩
  Classical.epsilon Pinned

end Widen

/-- A venue with a prescribed representation (often, the generator system). -/
structure Bedplate {ι : Type} (L : Lab ι) (G : Graph) where
  venue : L.Venue
  gen : G.Rep venue.C.Obj

@[instance_reducible]
def Scene.bedplate (A : Scene L) (m : Seal.Mode) : Bedplate L A.seed :=
  ⟨A.sec m, A.gen m⟩

namespace Bedplate

open Widen

variable (S T : Bedplate L G)

abbrev C := S.venue.C
abbrev price := S.venue.P.price

@[instance_reducible]
def pre {H : Graph} (f : H.Map G) : Bedplate L H := ⟨S.venue, S.gen.pre f⟩

/-- Pairwise common heart condition. -/
def Narrow : Prop :=
  ∀ i j, ∃ z ∈ L.tube, ∃ p,
    (S.price z).Ioc p (p + 1) (S.gen.obj i) ∧
    (S.price z).Ioc p (p + 1) (S.gen.obj j)

/-- The widening transfer condition. Requires graph pinning and display at
every price. These characterize a map out of the narrow interval; having
actual cuffs helps compare even at pencils covering few prices. -/
structure Widening (r : ℝ) (θ : S.C ⟶ T.C) : Prop where
  narrow : T.Narrow
  shows ⦃z⦄ : z ∈ L.tube → θ.Shows (S.price z) (T.price z) r
  pinned : ∃ q : T.gen ⟶ S.gen.post θ.h, Pinned q

/-- The chosen widening map. -/
def widen : S.C ⟶ T.C :=
  Classical.epsilon (fun θ => ∃ r, S.Widening T r θ)

abbrev Widens (r : ℝ) := S.Widening T r (S.widen T)

/-- The chosen natural transformation on seeds, from wider to image of narrower. -/
def resize : T.gen ⟶ S.gen.post (S.widen T).h :=
  pin _ _

end Bedplate

end OAI.NumberTheory.Langlands.LatticeModifications
