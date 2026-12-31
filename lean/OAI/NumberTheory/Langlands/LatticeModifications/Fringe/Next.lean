module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Strips
public import OAI.NumberTheory.Langlands.ResidueBundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Modify
public import OAI.NumberTheory.Langlands.AG.GrassBasic

/-!
# One vertex via Grassmannian
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG _root_.CategoryTheory Space

variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {X : Space k} [PerfectLocal p X] {G : GD X} [PerfectLocal p G.arr] {s : GhostSystem p G n}
  (L : s.Lat)
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

namespace Next

abbrev space := Grass L.red.val 1

section
variable {R S : Type} [CommRing R] [CommRing S] {M N : Type}
  [AddCommGroup M] [AddCommGroup N] [Module R M]

private lemma qcongr [Module S N] {σ : R →+* S} {f g : M →ₛₗ[σ] N} {a : IsBC f}
    {b : IsBC g} (x : QuotientPoint R M 1) (h : ∀ t, f t = g t) : x.map a = x.map b := by
  obtain rfl : f = g := LinearMap.ext h
  rfl

private lemma zig [Module R N] (e : M ≃ₗ[R] N) (x : QuotientPoint R M 1) :
    (x.map (IsBC.equiv e)).map (IsBC.equiv e.symm) = x := by
  rw [← QuotientPoint.map_comp]
  exact (qcongr x e.symm_apply_apply).trans (QuotientPoint.map_id x)

end

def nextLat (x : space L A) : Lat p n A :=
  (L.atPt x.base).modify (x.pt.map (IsBC.equiv (L.redEquiv x.base).symm))

lemma down (x : space L A) : Lat.Down 1 (L.atPt x.base) (nextLat L x) :=
  Lat.down_modify _

lemma realize (x : X A) {M : Lat p n A} (h : Lat.Down 1 (L.atPt x) M) :
    ∃ y : space L A, y.base = x ∧ nextLat L y = M :=
  ⟨⟨x,h.point.map (IsBC.equiv (L.redEquiv x))⟩,rfl,by
    simp only [nextLat, zig, Lat.modify_point]⟩

omit [PerfectRing k p] in
private lemma imod {M : Lat p n A} (q r : QuotientPoint A M.Red 1)
    (h : M.modify q = M.modify r) : q = r := by
  rw [← Lat.point_modify q, ← Lat.point_modify r]
  congr 1
  rw [h]

lemma ext (x y : space L A) (h : x.base = y.base) (e : nextLat L x = nextLat L y) :
    x = y := by
  obtain ⟨x,q⟩ := x
  obtain ⟨y,r⟩ := y
  obtain rfl : x = y := h
  congr 1
  rw [← zig (L.redEquiv x).symm q, ← zig (L.redEquiv x).symm r, imod _ _ e]

lemma map_next (φ : A ⟶ B) (x : space L A) :
    (nextLat L x).map φ.hom.toRingHom = nextLat L ((space L).map φ x) := by
  let u := Lat.Move.base p n φ.hom.toRingHom
  let y := (space L).map φ x
  have h : u.act (L.atPt x.base) = L.atPt y.base := L.map φ x.base
  change u.act ((L.atPt x.base).modify _) = (L.atPt y.base).modify _
  rw [Lat.Move.act_modify _ u h]
  congr 1
  rw [← Grass.pt_map_eq (show (space L).map φ x = y from rfl),
    ← QuotientPoint.map_comp, ← QuotientPoint.map_comp]
  apply qcongr
  intro v
  obtain ⟨t,rfl⟩ := L.residue_surj x.base v
  apply (L.redEquiv y.base).injective
  change L.redEquiv y.base (u.redMap h.le ((L.redEquiv x.base).symm (L.residue x.base t))) =
    L.redEquiv y.base ((L.redEquiv y.base).symm (L.red.val.map φ rfl (L.residue x.base t)))
  rw [LinearEquiv.apply_symm_apply, ← L.redEquiv_red, LinearEquiv.symm_apply_apply,
    Lat.Move.redMap_red, L.redEquiv_red, L.redEquiv_red]
  exact (L.map_proj _ L.down_shrink.le φ rfl t).symm

end Next

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
