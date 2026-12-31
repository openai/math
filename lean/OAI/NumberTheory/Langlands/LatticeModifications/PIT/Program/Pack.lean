module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arrow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Packet whiskering

For every program. Left whiskering by packet on any diagram of
compatible shape.
The shape category can also impose extra support restrictions on
arrows by its morphisms (e.g., compatible support).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory

namespace Program
variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {U : UFrame I}
variable {P : Program M U D ι}
variable {n : ℕ}

theorem Runs.wl {X : Board M D n} (a : P.Runs X) {p} (hp : P.ok p)
    (h : ∀ v, P.ok (p * X.obj v)) : P.Runs (X.wl p) where
  ok := h
  go t := .wl (a.ok _) (a.ok _) hp (a.go t)
  comm := {
    id v := by simpa using! (a.comm.id v).wl p.box
    seq h k := by simpa [MX.wl_seq] using! (a.comm.seq h k).wl p.box
  }

def Compatible (x p : P.Packet) :=
  P.ok (x.val * p.val)

variable {x p q r : P.Packet}

@[instance_reducible]
def pair (h : Compatible x p) : P.Packet :=
  ⟨_, show P.ok _ from h⟩

/-- Whisker an arrow on the left. -/
def whisk (a : Compatible x p) (b : Compatible x q) (f : p ⟶ q) : pair a ⟶ pair b :=
  P.arrow _ _ ((P.rep f).wl x.val.box)

theorem whisk_arrow (a : Compatible x p) (b : Compatible x q)
    {f} (h : P.Go false p.val q.val f) :
    whisk a b (P.arrow _ _ f) = P.arrow _ _ (f.wl _) := by
  rw [whisk, ← sub_eq_zero, ← map_sub, ← MX.wl_sub]
  exact P.arrow_zero _ _ (.wl p.ok q.ok x.ok (P.go_rep_arrow_sub _ _ h))

@[simp] theorem whisk_id (a : Compatible x p) :
    whisk a a (𝟙 p) = 𝟙 _ := by
  rw [← P.arrow_id, whisk_arrow _ _ (.id _), MX.wl_id]
  rfl

theorem whisk_comp (a : Compatible x p) (b : Compatible x q) (c : Compatible x r)
    (f : p ⟶ q) (g : q ⟶ r) :
    whisk a c (f ≫ g) = whisk a b f ≫ whisk b c g := by
  rw [comp_eq, whisk_arrow _ _ (.seq q.ok (P.go_rep f) (P.go_rep g)), MX.wl_seq]
  exact (P.arrow_comp (p := pair a) (q := pair b) (r := pair c) (.wl p.ok q.ok x.ok (P.go_rep f))
    (.wl q.ok r.ok x.ok (P.go_rep g))).symm

theorem whisk_add (a : Compatible x p) (b : Compatible x q) (f g : p ⟶ q) :
    whisk a b (f + g) = whisk a b f + whisk a b g := by
  rw [whisk, map_add, MX.wl_add, map_add]
  rfl

variable {C : Type*} [Category* C]

@[instance_reducible]
def acted (F : C ⥤ P.Packet) (d : ∀ y, Compatible x (F.obj y)) : C ⥤ P.Packet where
  obj y := pair (d y)
  map f := whisk (d _) (d _) (F.map f)
  map_id y := by rw [F.map_id, whisk_id]
  map_comp f g := by rw [F.map_comp, whisk_comp _ (d _)]

instance [Preadditive C] (F : C ⥤ P.Packet) [F.Additive]
    (d : ∀ y, Compatible x (F.obj y)) : (acted F d).Additive where
  map_add {y z} f g := by
    change whisk _ _ _ = _
    rw [F.map_add, whisk_add]
    rfl

end Program

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
