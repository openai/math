module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Museum

import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.Separated

/-! Points modulo exactly reframe. The injection check is done first on perfect tests. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open Langlands

open Langlands.AG Space _root_.CategoryTheory

lemma core_injective {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    [PerfectRing k p] {X : Space k} [IsPerfect p X]
    (h : Affine (Space.diagonal (toPt X))) (A : CommAlgCat.{0} k) :
    Function.Injective (X.map (core.proj p A)) := by
  intro x y e
  let d := Space.diagonal (toPt X)
  let t : Spec (core p A) ⟶ pb (toPt X) (toPt X) :=
    pb.lift (ofPoint x) (ofPoint y) rfl
  have pbk := pb.isPullback d t
  let Y := pb d t
  have ha : IsAffine Y := h pbk
  have : IsPerfect p (pt k) := ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(),rfl⟩⟩⟩
  have := (pb.isPullback (toPt X) (toPt X)).isPerfect p
  have := (isPerfect_spec p (core p A)).mpr inferInstance
  have : IsPerfect p Y := pbk.isPerfect p
  obtain ⟨z,_,hz⟩ := pbk.exists_app (X.map (core.proj p A) x) (core.proj p A)
    (Subtype.ext (Prod.ext rfl e))
  obtain ⟨w,hw⟩ := ((Space.isIso_iff_bijective _).mp (ha.isIso_coreProj p) A).2 z
  have hu : (pb.snd d t).app w = 𝟙 (core p A) := by
    apply core.ext p
    rw [Category.id_comp]
    change (Spec _).map (core.proj p A) ((pb.snd d t).app w) = _
    erw [← Hom.naturality, show (pb d t).map _ w = z from hw, hz]
  have v := pbk.w_app w
  rw [hu] at v
  have i : (pb.fst d t).app w = X.map (𝟙 _) x :=
    congrArg (pb.fst (toPt X) (toPt X)).app v
  have j : (pb.fst d t).app w = X.map (𝟙 _) y :=
    congrArg (pb.snd (toPt X) (toPt X)).app v
  simpa using i.symm.trans j

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

namespace Scene
variable (p : Scene Y D)

set_option backward.isDefEq.respectTransparency.types false in
lemma lift_arrow (x y : p.Frame (core R.p A)) {f} (h : p.piece.gd.Edge f
    (p.Frame.map (core.proj R.p A) x) (p.Frame.map (core.proj R.p A) y)) :
    ∃ g, p.piece.gd.Edge g x y := by
  let G := (MarkerPiece.action Y).gd
  let φ := core.map R.p (core.proj R.p A)
  have : IsIso φ := by
    dsimp only [φ]; rw [core.map_proj_self]; infer_instance
  have i : G.Edge f.val ((MarkerPiece.frames Y).map φ (p.raw x))
      ((MarkerPiece.frames Y).map φ (p.raw y)) := by
    have b := h.push (GD.restrictMap _ p.piece.locus.ι)
    exact ⟨b.src,b.tgt⟩
  have j := i.map (inv φ)
  simp only [← map_comp, IsIso.hom_inv_id, map_id] at j
  exact ⟨⟨x,y,G.arr.map (inv φ) f.val,j.src,j.tgt⟩,rfl,rfl⟩

lemma orbits_core : IsIso ((Orbits p.piece.gd).coreProj R.p) := by
  apply (Space.isIso_iff_bijective _).2
  intro A
  constructor
  · intro x y e
    obtain ⟨x,rfl⟩ := ink_surjective _ x
    obtain ⟨y,rfl⟩ := ink_surjective _ y
    obtain ⟨_,h⟩ := (ink_eq _).mp e
    exact (ink_eq _).mpr (p.lift_arrow x y h)
  · rintro t
    obtain ⟨x,rfl⟩ := ink_surjective _ t
    obtain ⟨y,rfl⟩ := p.piece.cover_core x
    exact ⟨(ink p.piece.gd).app y, rfl⟩

lemma perfect : IsPerfect R.p p.Plate := by
  have := p.orbits_core
  have : PerfectLocal R.p (Orbits p.piece.gd) := ⟨.of_iso _⟩
  exact PerfectLocal.isPerfect _

variable [S.DuneLaw]

lemma edge_perfect [PerfectRing A R.p] [Zariski p.Base] [Zariski p.s.space]
    (x y : p.Frame A) (e : p.hang.app x = p.hang.app y) :
    ∃ f, p.piece.gd.Edge f x y := by
  let c : Canvas p (core R.p A) := ⟨p.pole.app x,(p.raw x).badge,rfl⟩
  refine c.sitter.reflect (fun u v h => (pb.isPullback p.screen c.glint).app_ext ?_)
    (𝟙 _) (p.Base.map_id _).symm e
  exact (h.app (pb.fst _ _)).eq

lemma honest [ChartedAPI R.k] (g : Gallery S) (v : Y.Valid) (h : House p.Plate) :
    Honest p.piece.gd p.hang := by
  have : QcSepScheme p.Base := (g.loci _).qcSepScheme
  have := (v.charted.red p.s.closed.isLocallyClosed).fpqcSheaf
  have := h.qcSep
  have := p.perfect
  intro A x y e
  obtain ⟨x,rfl⟩ := p.piece.cover_core x
  obtain ⟨y,rfl⟩ := p.piece.cover_core y
  rw [p.hang.naturality,p.hang.naturality] at e
  have d : ClosedImm (Space.diagonal p.Plate.toPt) := (QcSepScheme.separated (X := p.Plate)).diagonal
  obtain ⟨_,i⟩ := p.edge_perfect x y (core_injective R.p d.affine A e)
  exact existsUnique_of_exists_of_unique ⟨_, i.map _⟩ (fun _ _ => p.unique_arrow)

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
