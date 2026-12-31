module

public import OAI.NumberTheory.Langlands.LatticeModifications.Panel

/-! # Panel over perfect tests -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.chain
open AG Space panel

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {s : Step n E}
    {A : CommAlgCat.{0} k} [PerfectRing A p]

abbrev PanelQ (s : Step n E) (x : latSpace p k n E A) :=
  QuotientPoint A ((latSpace.red p k n s.factor).obj x) s.grRank

/-- Panel as a function on the possible targets. -/
def sector {x y : latSpace p k n E A} (h : latSpace.Edge s x y) : PanelQ s x :=
  ((panel p k s).app (Path.single s x y h)).pt

variable {x y : latSpace p k n E A}

def PanelQ.red (q : PanelQ s x) :
    QuotientPoint A (lat.lattice (x s.factor)).Red s.grRank :=
  let e := lat.redEquiv (lat.pt_lattice (x s.factor))
  ⟨q.1.comap e.toLinearMap,
   q.2.equiv (Submodule.Quotient.equiv _ _ e
    (Submodule.map_comap_eq_of_surjective (f := e.toLinearMap) e.surjective _)).symm⟩

omit [Finite E] in
lemma PanelQ.red_injective : Function.Injective (red (s := s) (x := x)) := by
  intro q q' h
  exact QuotientPoint.ext (Submodule.comap_injective_of_surjective
    (f := (lat.redEquiv (lat.pt_lattice (x s.factor))).toLinearMap)
    (lat.redEquiv _).surjective (congrArg QuotientPoint.kernel h))

open latSpace
omit [Finite E] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.latSpace.edge_lattices :
    Lats.Edge s (lattices x) (lattices y) ↔ Edge s x y := by
  rw [← Lats.pt_edge,pt_lattices,pt_lattices]

lemma sector_red (h : latSpace.Edge s x y) :
    PanelQ.red (sector h) = (latSpace.edge_lattices.mpr h).point := by
  apply QuotientPoint.ext
  ext w
  obtain ⟨v,rfl⟩ := (lat.lattice (x s.factor)).surjective_red w
  have d := (Lats.edge_iff.mp (edge_lattices.mpr h)).1
  refine Iff.trans ?_ (Lat.mem_modify d.point v)
  rw [Lat.modify_point]
  change lat.redEquiv (lat.pt_lattice (x s.factor)) _ ∈ (sector h).kernel ↔ _
  rw [lat.redEquiv_red]
  exact panel_test (Path.single s x y h) v

lemma sector_eq (q : PanelQ s x) (h : Edge s x y) :
    sector h = q ↔ lattices y = (lattices x).modify s q.red := by
  rw [← PanelQ.red_injective.eq_iff,sector_red]
  have e := edge_lattices.mpr h
  constructor
  · intro a; rw [← a,Lats.modify_point]
  · intro a
    change e.point = _
    revert e
    rw [a]
    intro _
    exact Lats.point_modify _

lemma exists_sector (q : PanelQ s x) : ∃ y, ∃ h : Edge s x y, sector h = q :=
  ⟨((lattices x).modify s q.red).pt,
    edge_lattices.mp (by rw [lattices_pt]; exact Lats.edge_modify _),
    (sector_eq ..).mpr (lattices_pt _)⟩

lemma sector_ext {z : latSpace p k n E A} (h : Edge s x y) (h' : Edge s x z)
    (e : sector h = sector h') : y = z := by
  rw [← pt_lattices y,← pt_lattices z, (sector_eq _ _).mp e,
    sector_red,Lats.modify_point]

lemma panel_bijective :
    Function.Bijective (fun x : chain p k [s] A => (panel ..).app x) := by
  constructor
  · intro c d
    rw [Path.eq_single c, Path.eq_single d]
    suffices ∀ x y x' y' : latSpace p k n E A, ∀ h h',
        (panel p k s).app (Path.single s x y h) = (panel ..).app (Path.single s x' y' h') →
          Path.single (R := Edge) s x y h = Path.single s x' y' h' from this _ _ _ _ _ _
    intro x y x' y' h h' e
    have hx : x = x' := congrArg Grass.Point.base e
    subst x'
    have : sector h = sector h' :=
      eq_of_heq (Grass.Point.mk.inj e).2
    have := sector_ext _ _ this
    subst y'
    rfl
  · rintro ⟨x,q⟩
    obtain ⟨y,h,rfl⟩ := exists_sector q
    exact ⟨Path.single s x y h,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.chain
