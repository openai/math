module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.MarkCell
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-! # Relative cell for a 1-motive -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace AGp

variable {k : Type} [CommRing k] {G H : AGp (Sp k)}
variable {R : Type} [CommRing R] {s : (Sp k).pt R}

/-- Rational point as section. -/
def asSection (G : AGp (Sp k)) (x : G.ratPt) : SFT.base (Sp k) ⟶ G.alg :=
  G.ofPt (fun _ => G.ratMap _ x) (by intros; simp)

@[simp] lemma run_asSection (x : G.ratPt) (p : (SFT.base (Sp k)).pt s) :
    G.run (G.asSection x) p = G.ratMap s x := by simp [asSection]

lemma asSection_pt (x : G.ratPt) (p : (SFT.base (Sp k)).pt s) :
    (G.asSection x).pt p = G.rawEquiv s (G.ratMap s x) := by rw [← raw_run, run_asSection]

@[simp] lemma asSection_zero : G.asSection 0 = G.zeroHom :=
  G.run_ext (by intros; simp)

@[reassoc (attr := simp)] lemma asSection_alg (f : G ⟶ H) (x : G.ratPt) :
    G.asSection x ≫ f.alg = H.asSection (f.pt _ x) :=
  H.run_ext (fun _ => by rw [run_comp_alg]; simp)

@[simp] lemma asSection_run (f : SFT.base (Sp k) ⟶ G.alg)
    (p : (SFT.base (Sp k)).pt (Sp.pt (.id k))) :
    G.asSection (G.run f p) = f := by
  apply G.run_ext
  intro R _ s q
  rw [run_asSection, ratMap, ← run_transferPt]
  congr 1; apply Subsingleton.elim

def asSectionEquiv (G : AGp (Sp k)) :
    G.ratPt ≃ (SFT.base (Sp k) ⟶ G.alg) where
  toFun := G.asSection
  invFun f := G.run f (SFT.basePt _)
  left_inv _ := by simp
  right_inv _ := by simp

@[simp] lemma asSectionEquiv_apply (x : G.ratPt) : G.asSectionEquiv x = G.asSection x := rfl

end AGp

namespace OneMotive

variable {k : Type} [Field k] {M : OneMotive k}

/-- Markers include the basepoint. -/
abbrev Markers (M : OneMotive k) := Option (Fin M.r)

def index (M : OneMotive k) : M.Markers → M.Y
  | none => 0
  | some i => Pi.single i 1

@[simp] lemma index_none : M.index none = 0 := rfl
@[simp] lemma index_some (i : Fin M.r) : M.index (some i) = Pi.single i 1 := rfl

def markers (M : OneMotive k) (i : M.Markers) : SFT.base (Sp k) ⟶ M.G.alg :=
  M.G.asSection (M.u (M.index i))

/-- The geometric cell, for forming relative homology in degree 1. -/
abbrev cell (M : OneMotive k) := M.G.alg.markCell M.markers

@[simp] lemma markers_none : M.markers none = M.G.zeroHom := by simp [markers]
lemma markers_some (i : Fin M.r) :
    M.markers (some i) = M.G.asSection (M.u (Pi.single i 1)) := rfl

@[simp] lemma run_markers (i : M.Markers) {R : Type} [CommRing R] {s : (Sp k).pt R}
    (p : (SFT.base (Sp k)).pt s) :
    M.G.run (M.markers i) p = M.G.ratMap s (M.u (M.index i)) :=
  AGp.run_asSection ..

namespace VecExt

def markers (E : M.VecExt) (i : M.Markers) : SFT.base (Sp k) ⟶ E.total.alg :=
  E.total.asSection (E.u (M.index i))

abbrev cell (E : M.VecExt) := E.total.alg.markCell E.markers

@[reassoc (attr := simp)] lemma markers_p (E : M.VecExt) (i : M.Markers) :
    E.markers i ≫ E.p.alg = M.markers i := by
  rw [markers, AGp.asSection_alg, E.projects]; rfl

abbrev cellMap (E : M.VecExt) : E.cell ⟶ M.cell :=
  SFT.markCellMap E.p.alg id E.markers_p

end VecExt
end OneMotive
end OAI.NumberTheory.Transcendence
