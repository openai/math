module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cloth
public import OAI.NumberTheory.Langlands.DG.Graph.Dap
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Buoy

/-!
# From wet overlap to dry patch

Cloths on graphs. A regatta for one cloth dry, with sparsely indexed cloths on the wet
fibers; all cash rows, wires and threads have common sparse representatives on a high
part of the dry cloth.

For two regattas with wet overlaps, we get a patch, by lifting the overlap isomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open DG _root_.CategoryTheory Filter BUP

set_option autoImplicit false


variable {M : Type} {T : Type} [SmallCategory T]
variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {K : BUP U C}
variable {G : Graph} {H : I → Graph}

variable (d : ∀ i, G.Dap (H i)) {p : I → Prop}
variable (a : Cloth G T M K.cat) (w : ∀ i, p i → Cloth (H i) T M (C i))
    (l : Filter T)

structure Boat (v : G.Obj) (x : T) where
  on : I → Prop
  active : ∀ i, on i → p i
  ok : ∀ i, on i → (d i).ok v
  m : K.Moor on (fun i h =>
    ((w i (active i h)).row ((d i).obj _ (ok i h)) x).src) (a.row v x).src
  floats : Buoyed (a.row v x)
    (fun i h => (w i (active i h)).row ((d i).obj _ (ok i h)) x) m

section
variable {d a w}

def Runs {v x y} (r : Boat d a w v x) (s : Boat d a w v y) (f : x ⟶ y) :=
  ∃ t : r.m.Haul s.m (a.thread v f),
    ∀ᶠ i in U.f, ∀ h k,
      t.sees i h k = (w i (r.active i h)).thread ((d i).obj v (r.ok i h)) f

def Swims {v v' x} (r : Boat d a w v x) (s : Boat d a w v' x) (e : G.edge v v') :=
  ∃ t : r.m.Haul s.m (a.wire e x),
    ∀ᶠ i in U.f, ∀ z h k,
      t.sees i h k = (w i (r.active i h)).wire ((d i).map e z (r.ok i h) (s.ok i k)) x

end

structure Regatta where
  ok : G.Obj → T → Prop
  high v : ∀ᶠ x in l, ok v x
  boat v x : ok v x → Boat d a w v x
  thread v {x y} (f : x ⟶ y) (h k) : Runs (boat v x h) (boat v y k) f
  wire {v v'} (e : G.edge v v') : ∀ᶠ x in l, ∀ h k,
    Swims (boat v x h) (boat v' x k) e

variable {d a w l} {a' : Cloth G T M K.cat} {p' : I → Prop}
    {w' : ∀ i, p' i → Cloth (H i) T M (C i)}
    (k : K.Afloat)
include k

private lemma crossBoat {q : I → Prop} (b : ∀ᶠ i in U.f, q i)
    (e : ∀ i, q i → ∀ h k, (w i h).Overlap (w' i k))
    {v x} (r : Boat d a w v x) (s : Boat d a' w' v x) :
    ∃ (c : a.row v x ≅ a'.row v x) (t : r.m.Haul s.m c.hom.src),
      ∀ i z h k, t.sees i h k =
        ((e i z (r.active i h) (s.active i k)).iso ((d i).obj v (r.ok i h)) x).hom.src := by
  let g i z h k := (e i z (r.active i h) (s.active i k)).iso ((d i).obj v (r.ok i h)) x
  obtain ⟨f,t,ht⟩ := r.m.iso s.m k b (fun i z h k => Row.srcIso (g i z h k))
  obtain ⟨c,e⟩ := r.floats.compare s.floats k b g f t (Eventually.of_forall ht)
  exact ⟨c,labelHaul t e.symm,ht⟩

theorem Regatta.patch (dtotal : Graph.Dap.Total U.f d)
    (r : Regatta d a w l) (s : Regatta d a' w' l)
    (o : ∀ᶠ i in U.f, ∀ h k, (w i h).Equal (w' i k)) :
    Nonempty (a.Patch a' l) := by
  let q i := ∀ h k, (w i h).Equal (w' i k)
  let e i (z : q i) h k := (z h k).some
  let ok v x := r.ok v x ∧ s.ok v x
  choose c t ht using fun v x (h : ok v x) =>
    crossBoat k o e (r.boat v x h.1) (s.boat v x h.2)
  refine ⟨ok,fun v => (r.high v).and (s.high v),c,?_,?_⟩
  · intro v x y f h g
    obtain ⟨a,ha⟩ := r.thread v f h.1 g.1
    obtain ⟨b,hb⟩ := s.thread v f h.2 g.2
    apply a.detect_sq (t v y g) (t v x h) b k
    filter_upwards [o,ha,hb] with i z ha hb p q r' s'
    rw [ha,hb,ht _ _ _ i z,ht _ _ _ i z]
    exact Cloth.Overlap.thread ..
  · intro v v' f
    filter_upwards [r.wire f,s.wire f] with x a b h g
    obtain ⟨a,ha⟩ := a h.1 g.1
    obtain ⟨b,hb⟩ := b h.2 g.2
    apply a.detect_sq (t v' x g) (t v x h) b k
    filter_upwards [o,ha,hb,dtotal.has f] with i z ha hb l p q r' s'
    rw [ha l,hb l,ht _ _ _ i z,ht _ _ _ i z]
    exact Cloth.Overlap.wire ..

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
