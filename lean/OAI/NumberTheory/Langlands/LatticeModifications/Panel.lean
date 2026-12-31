module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
public import OAI.NumberTheory.Langlands.LatticeModifications.Modify
public import OAI.NumberTheory.Langlands.ResidueBundle
public import OAI.NumberTheory.Langlands.AG.Grass.Lift

/-! # One step as a Grassmannian -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) {E : Type} {A : CommAlgCat.{0} k} [PerfectRing A p]

namespace latSpace

abbrev red (e : E) : QC (latSpace p k n E) :=
  (QC.pull (pi.π _ e)).obj (lat.red p k n)

lemma hasRank_red (e : E) : (red p k n e).HasRank n :=
  (lat.hasRank_red ..).pull _

variable {p k n}
def lattices (x : latSpace p k n E A) : Lats p n E A :=
  fun e => lat.lattice (x e)

lemma pt_lattices (x : latSpace p k n E A) : (lattices x).pt = x :=
  funext fun _ => lat.pt_lattice _

lemma lattices_pt (x : Lats p n E A) : lattices x.pt = x :=
  funext fun _ => lat.lattice_pt _

end latSpace

variable {p k n}

namespace lat

def family {X : Space k} (f : X ⟶ lat p k n) :
    (GhostSystem.trivial p (GD.discrete X) n).Lat where
  atPt x := lattice (f.app x)
  map φ x := by
    rw [Hom.naturality]
    exact (universal p k n).map φ _
  act a := Lat.gauge_one _

variable {X : Space k} [PerfectLocal p X] (f : X ⟶ lat p k n)

def reductionIso : (family f).red.val ≅ (QC.pull f).obj (red p k n) :=
  ((family f).exists_redIso f (fun _ _ _ => pt_lattice _)).choose

lemma reductionIso_residue (x : X A) (v) :
    (reductionIso f).hom.app x ((family f).residue x v) =
      residue (pt_lattice (f.app x)) v :=
  ((family f).exists_redIso f (fun _ _ _ => pt_lattice _)).choose_spec A x v

end lat
namespace chain.panel

variable (p k) (s : Step n E)
abbrev input := src p k [s] ≫ pi.π _ s.factor

abbrev high := lat.family (input p k s)
abbrev low := (lat.family (tgt p k [s] ≫ pi.π _ s.factor)).shrink s.grShift

variable {p k s} in
lemma edge (x : chain p k [s] A) :
    Lats.Edge s (latSpace.lattices x.src) (latSpace.lattices x.tgt) := by
  rw [← Lats.pt_edge, latSpace.pt_lattices,latSpace.pt_lattices]
  exact x.edge_single

lemma down :
    GhostSystem.Lat.Down s.grRank (high p k s) (low p k s) :=
  fun _ _ x => (Lats.edge_iff.mp (edge x)).1

variable [Finite E]

abbrev quotient : QC (chain p k [s]) :=
  ((high p k s).quot (low p k s) (down ..).le).val

def project :
    (QC.pull (src p k [s])).obj (latSpace.red p k n s.factor) ⟶ quotient p k s :=
  (lat.reductionIso (input p k s)).inv ≫ ((high p k s).π (low ..) (down ..).le).hom

lemma surjective_project : QC.Surjective (project p k s) :=
  fun _ x => ((high p k s).surjective_π (low ..) (down ..).le x).comp
    (fun v => ⟨_, QC.inv_hom_app (lat.reductionIso (input ..)) x v⟩)

lemma quotient_rank : (quotient p k s).HasRank s.grRank :=
  (down p k s).hasRank

end chain.panel

namespace chain
open panel
variable (p k) [Finite E] (s : Step n E)

/-- Panel Grassmannian parameter. -/
def panel : chain p k [s] ⟶ Grass (latSpace.red p k n s.factor) s.grRank :=
  Grass.lift (src p k [s]) _ (quotient_rank ..) _ (surjective_project ..)

@[reassoc (attr := simp)] lemma panel_π : panel p k s ≫ Grass.π .. = src .. := rfl

variable {p k s}

/-- Characterizing test: the quotient kills residues exactly for vectors lying
in the (appropriately shrunk) target lattice in the active factor. -/
lemma panel_test (x : chain p k [s] A) (v) :
    lat.residue (lat.pt_lattice (x.src s.factor)) v ∈
      ((panel ..).app x).pt.kernel ↔
    v.val ∈ (shrinkBy s.grShift (lat.lattice (x.tgt s.factor))).sub := by
  change (project p k s).app x (lat.residue (lat.pt_lattice ((input ..).app x)) v) = 0 ↔ _
  erw [← lat.reductionIso_residue,project, QC.comp_app,QC.inv_hom_app]
  erw [GhostSystem.Lat.π_residue]
  exact (down p k s).proj_eq_zero x v

end OAI.NumberTheory.Langlands.LatticeModifications.chain

