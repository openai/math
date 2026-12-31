module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Blot
public import OAI.NumberTheory.Langlands.LatticeModifications.Recipe

/-! # Projective bundle presentations of wing spaces -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (x y : Step n E)
  {A : CommAlgCat.{0} k} [PerfectRing A p]

section

variable {k} {X Y : Space k} {f : X ⟶ Y}

/-- A projective bundle chart on perfect points, identifying a given line. -/
def Presents (r : ℕ) (f : X ⟶ Y) (L : QC X) : Prop :=
  ∃ (V : QC Y) (_ : V.HasRank r) (g : X ⟶ Grass V 1),
    g ≫ Grass.π .. = f ∧ PerfectEquiv p g ∧ Nonempty (L ≅ (QC.pull g).obj (Grass.Q ..))

variable {p} [PerfectLocal p X] [PerfectLocal p Y]
  {r s : ℕ} {d : Bool} {G M : X ⟶ lat p k n} {H L : Y ⟶ lat p k n}

private lemma Ribbon.iso (h : Ribbon d r G M) {G' M' : X ⟶ lat p k n}
    (h' : Ribbon d s G' M') (e : G = G') (b : M = M') :
    h.sheet.obj = h'.sheet.obj := by
  subst G' M'; cases d <;> rfl

lemma Param.presents (w : Param d r f H L M)
    {Z : QC X} (eq : Nonempty (Z ≅ w.mid.sheet.obj)) :
    Presents p r f Z := by
  obtain ⟨g, a, b, ⟨c⟩⟩ := w.projective
  exact ⟨_, w.base.rank, g, a, b, ⟨eq.some ≪≫ c⟩⟩

end

open Corr.Recipe

/-- The signed gap on a single y-edge; a line when y rank one. -/
def singleLine : QC (chain p k [y]) := (single p k y).sheet.obj

lemma singleLine_rank : (singleLine p k y).HasRank y.rank := (single p k y).rank

variable (t : Bool)

lemma side_iso :
    Nonempty (line p k x y t ≅ (QC.pull (pair.side p k x y t)).obj (singleLine p k y)) := by
  rcases y with ⟨i, d, r, a, b⟩
  cases d
  · let y : Step n E := ⟨i, false, r, a, b⟩
    exact (single p k y).base_iso (pair.side p k x y t)
  · let y : Step n E := ⟨i, true, r, a, b⟩
    exact (single p k y).base_iso (pair.side p k x y t)

lemma line_rank : (line p k x y t).HasRank y.rank := by
  unfold line
  split
  · exact pair.page_rank ..
  · exact QC.HasRank.dual (E := pair.pageBund ..) (pair.page_rank ..)

def outerLine : QC (center p k x y t) :=
  (QC.pull (inc p k x y t ≫ leaf p k x y t)).obj (singleLine p k y)

lemma outerLine_rank : (outerLine p k x y t).HasRank y.rank :=
  (singleLine_rank ..).pull _

lemma wing_iso :
    Nonempty ((QC.pull (showWing p k x y t)).obj (line p k x y t) ≅
      (QC.pull (inner p k x y t)).obj (outerLine p k x y t)) := by
  unfold outerLine
  refine ⟨(QC.pull _).mapIso (side_iso p k x y t).some ≪≫ ?_⟩
  have e : showWing p k x y t ≫ pair.side p k x y t =
      inner p k x y t ≫ inc p k x y t ≫ leaf p k x y t := by
    rw [← enter_leaf, ← Category.assoc, (wing_pb ..).w, Category.assoc]
  exact eqToIso (congrArg (fun f => (QC.pull f).obj (singleLine p k y)) e)

lemma outer_presents (hy : y.rank = 1) :
    Presents p (width x y t) (outer p k x y t) (outerLine p k x y t) := by
  let u := inc p k x y t ≫ leaf p k x y t
  refine (outer_param hy).presents ⟨((single p k y).base_iso u).some.symm ≪≫
    eqToIso (Ribbon.iso _ _ ?_ rfl)⟩
  unfold u chain.panel.input outer input
  rw [Category.assoc, Category.assoc, ← (host_pb ..).w_assoc]

lemma inner_presents (hy : y.rank = 1) :
    Presents p (width x y (!t) + 1) (inner p k x y t)
      ((QC.pull (showWing p k x y t)).obj (line p k x y (!t))) := by
  let u := showWing p k x y t ≫ pair.side p k x y (!t)
  refine (inner_param hy).presents ⟨(QC.pull _).mapIso (side_iso p k x y (!t)).some ≪≫
    ((single p k y).base_iso u).some.symm ≪≫ eqToIso (Ribbon.iso _ _ ?_ rfl)⟩
  unfold u chain.panel.input innerHigh input
  rw [Category.assoc, ← Category.assoc (pair.side ..), ← stem_slot,
    Category.assoc, ← Category.assoc, route, Category.assoc]

lemma wing_cuts : Cuts (showWing p k x y t) (fromSide y t) := by
  intro A _
  refine ⟨fun a _ => (cut t _).mpr ⟨_, rfl⟩,
    ((Space.mono_iff_injective _).mp inferInstance A).injOn, ?_⟩
  intro a h
  obtain ⟨w, e⟩ := (cut ..).mp h
  exact ⟨w, Set.mem_univ _, e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
