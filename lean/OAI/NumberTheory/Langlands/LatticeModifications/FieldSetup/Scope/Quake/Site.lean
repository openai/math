module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Input
public import OAI.NumberTheory.Langlands.Offset

/-!
# Trajectories at sites

The data are still raw. Representatives are chosen arbitrarily here (their
independence for physical measurements requires proof).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix MGL

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

namespace Scope

variable {S} {p : Nat.Primes} {l : S.Scope p}

namespace Quake

variable (q : l.Quake) {s : Bool}

/-- Plates giving a geometric string (adelic base not specified here). -/
structure Presents (X : l.Plate q.shape s) (x : q.String s) : Prop where
  z (i) : X.z i = (q.tag i).z
  vertex (j) : Coset.mk (AinfC p) (X.vertex j) = x.lat j
  aux (i) : Coset.mk (AinfC p) (fun _ : Unit ↦ X.aux i) = x.aux i

variable (h : MGL S.n (Adele F)) (x : q.String s)

def plate : l.Plate q.shape s where
  h := h
  z i := (q.tag i).z
  vertex j := (Coset.mk_surjective (x.lat j)).choose
  aux i := (Coset.mk_surjective (x.aux i)).choose ()

lemma presents_plate : q.Presents (q.plate h x) x where
  z _ := rfl
  vertex j := (Coset.mk_surjective (x.lat j)).choose_spec
  aux i := (Coset.mk_surjective (x.aux i)).choose_spec

@[simp]
lemma plate_h : (q.plate h x).h = h := rfl

def traj (d : S.Dial) (b : Option S.clock.Aux) : Traj p (S.Idx b) :=
  (q.plate h x).traj d b

namespace Site

variable {q} (x : q.Site s)

def base := (toAuto_surjective x.label).choose

lemma toAuto_base : toAuto x.base = x.label := (toAuto_surjective x.label).choose_spec

def traj (d : S.Dial) (b : Option S.clock.Aux) : Traj p (S.Idx b) :=
  q.traj x.base x.string d b

def offset (g : Offset S.n F) : q.Site s :=
  ⟨x.string, (Offset.adel g)⁻¹ • x.label⟩

end Site

def Pair.offset {q : l.Quake} (x : q.Pair) (g : Offset S.n F) : q.Pair :=
  ⟨x.string, (Offset.adel g)⁻¹ • x.label, x.compat⟩

end Quake
end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
