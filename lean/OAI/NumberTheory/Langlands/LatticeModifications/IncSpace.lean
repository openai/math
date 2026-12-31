module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Incidence
public import OAI.NumberTheory.Langlands.ResidueBundle
public import OAI.NumberTheory.Langlands.AG.Space.PointValues

public import OAI.NumberTheory.Langlands.AG.PerfectionClosed
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.LatticeModifications.LatTest

/-! # Closed incidence predicate -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.CategoryTheory _root_.OAI.NumberTheory.Langlands.Witt

variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {X : Space k} {A B : CommAlgCat.{0} k}

lemma Lat.pt_within [PerfectRing A p] {L M : Lat p n A} {d : ℕ} :
    Within d L.pt M.pt ↔ Within d L M := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => h.map shrinkHom_pt⟩
  · rw [← pt_le,shrinkHom_pt.shrink]; exact h.1
  · rw [← pt_le,shrinkHom_pt.shrink]; exact h.2

lemma Lat.pt_commens [PerfectRing A p] {L M : Lat p n A} :
    Commens L.pt M.pt ↔ Commens L M :=
  exists_congr fun _ => pt_within

namespace lat

lemma map_lattice [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : lat p k n A) :
    (lattice x).map φ.hom.toRingHom = lattice ((lat p k n).map φ x) :=
  (universal ..).map φ x

/-- Pairwise commensurable families on perfect tests (no uniform bound). -/
def Close (f g : X ⟶ lat p k n) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A), Commens (f.app x) (g.app x)

variable {f g : X ⟶ lat p k n}

lemma Close.symm (h : Close f g) : Close g f := fun _ _ x => (h x).symm

lemma Close.lattice [PerfectRing A p] (h : Close f g) (x : X A) :
    Commens (lattice (f.app x)) (lattice (g.app x)) :=
  Lat.pt_commens.mp (by rw [pt_lattice,pt_lattice]; exact h x)

lemma Close.closed_le (h : Close f g) :
    ∃ S : Set X.Pt, IsClosed S ∧ ∀ {A : CommAlgCat.{0} k} [PerfectRing A p]
      (x : X A), f.app x ≤ g.app x ↔ ∀ t, point x t ∈ S := by
  let v {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :=
    lat.lattice (f.app x) ≤ lat.lattice (g.app x)
  have mv {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
      (φ : A ⟶ B) (x : X A) : v (X.map φ x) ↔
        (lat.lattice (f.app x)).map φ.hom.toRingHom ≤
        (lat.lattice (g.app x)).map φ.hom.toRingHom :=
    by rw [map_lattice,map_lattice,← f.naturality, ← g.naturality]
  obtain ⟨S,hS⟩ := valuesPerfect p (fun _ _ _ _ _ => v)
    (fun _ _ _ _ _ _ _ _ _ _ φ x => propext ((mv φ x).trans
      (Lat.commens_le_iff (h.lattice x) _ φ.hom.toRingHom.injective)))
  refine ⟨S,?_,?_⟩
  · refine isOpen_compl_iff.mp (pt_isOpen_perfect p _ (fun A _ x => ?_))
    obtain ⟨I,hI⟩ := Lat.le_ideal' (h.lattice x)
    have eq : point x ⁻¹' S = PrimeSpectrum.zeroLocus (I : Set A) := by
      ext t
      obtain ⟨K,_,_,_,_,φ,rfl⟩ := residuePerfect p t
      change S (point x _) ↔ I ≤ _
      rw [← point_map,hS,mv,hI]
      rfl
    erw [Set.preimage_compl,eq]
    exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  · intro A _ x
    rw [← pt_lattice (f.app x), ← pt_lattice (g.app x),Lat.pt_le]
    constructor
    · intro hx t
      obtain ⟨K,_,_,_,_,φ,rfl⟩ := residuePerfect p t
      change S (point x _)
      rw [← point_map,hS,mv]
      exact Lat.map_mono _ hx
    intro hx
    refine Lat.field_le (h.lattice x) ?_
    intro K _ _ _ ρ
    let := (ρ.comp (algebraMap k A)).toAlgebra
    let φ : A ⟶ CommAlgCat.of k K := CommAlgCat.ofHom { ρ with commutes' := fun _ => rfl }
    exact (mv φ x).mp ((hS K _).mp (by rw [point_map]; exact hx _))


private lemma back_le {x y : lat p k n (core p A)}
    (h : (lat p k n).map (core.proj p A) x ≤ (lat p k n).map (core.proj p A) y) :
    ZLocal A fun φ =>
      (lat p k n).map (core.map p φ) x ≤ (lat p k n).map (core.map p φ) y := by
  obtain ⟨x,rfl⟩ : ∃ L : Raw p k n A, Lat.pt (A := core p A) L = x := ⟨_,pt_lattice _⟩
  obtain ⟨y,rfl⟩ : ∃ L : Raw p k n A, Lat.pt (A := core p A) L = y := ⟨_,pt_lattice _⟩
  rw [← eta_eq,← eta_eq] at h
  refine (local_of_eta_le h).mono fun φ he => ?_
  erw [← Lat.pt_map,← Lat.pt_map,Lat.pt_le]
  exact he

def le (f g : X ⟶ lat p k n) : Subsp X where
  mem x := f.app x ≤ g.app x
  map φ x h := by rw [f.naturality,g.naturality]; exact map_le φ h

instance [PerfectLocal p X] : PerfectLocal p (le f g).space := by
  apply Subsp.perfectLocal
  intro A x h
  change f.app _ ≤ g.app _ at h
  rw [f.naturality,g.naturality] at h
  refine (back_le h).mono fun φ he => ?_
  rw [← f.naturality,← g.naturality] at he
  exact he

lemma Close.closedImm [PerfectLocal p X] (h : Close f g) : ClosedImm (le f g).ι := by
  obtain ⟨T,ht,e⟩ := h.closed_le
  refine Subsp.perfect_closedImm _ p ?_ ht e
  intro A x hx
  change f.app x ≤ _
  refine le_local (ZLocal.mono hx fun φ h => ?_)
  rw [← f.naturality,← g.naturality]
  exact h

end lat
end OAI.NumberTheory.Langlands.LatticeModifications
