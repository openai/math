module

public import OAI.NumberTheory.Langlands.LatticeModifications.Furnace
import OAI.NumberTheory.Langlands.LatticeModifications.ChartAgreement
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Light

/-!
# Locality and countable range of a furnace
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

variable {K : Ac.{0}} [Tensor K]

section

open RotorSet

private lemma arrow_pad {X Y X' Y' Z Z' : K} {f : Mor X (Y ⊗ₒ X)}
    {f' : Mor X' (Y' ⊗ₒ X')} (h : ArrowEq f f') (y : Y = Y') (z : Z = Z') :
    ArrowEq (pad f Z) (pad f' Z') :=
  (h.wr z).seq (ArrowEq.assoc y h.src z)

private lemma arrow_carry {X Y X' Y' Z Z' : K} {f : Mor X (Y ⊗ₒ X)}
    {f' : Mor X' (Y' ⊗ₒ X')} {e : IsoA X Z} {e' : IsoA X' Z'}
    (h : ArrowEq f f') (y : Y = Y') (i : ArrowEq e.hom e'.hom) :
    ArrowEq (carry f e) (carry f' e') :=
  i.invIso.seq (h.seq (i.wl y))

private lemma make_local {α : Type} [DecidableEq α]
    {X X' Y Y' : α → K}
    {f : ∀ i, Mor (X i) (Y i ⊗ₒ X i)} {f' : ∀ i, Mor (X' i) (Y' i ⊗ₒ X' i)}
    {H : Finset α} {j : α} (hj : j ∈ H)
    (x : ∀ i ∈ H, X i = X' i) (y : Y j = Y' j) (a : ArrowEq (f j) (f' j)) :
    ArrowEq ((make f).turn H j) ((make f').turn H j) := by
  have c := cat_sdiff (Finset.singleton_subset_iff.mpr hj)
  have g := tensorBook.agrees x
  simp only [make, extend,
    dite_eq_left ((tensorBook.strong X H).mul_iso c (Finset.Subset.refl _)),
    dite_eq_left ((tensorBook.strong X' H).mul_iso c (Finset.Subset.refl _))]
  refine arrow_carry (arrow_pad (arrow_carry a y ?_) y (g.obj c.right)) y ?_
  · exact tensorBook.one_congr (x j hj)
  · exact g.mul c (Finset.Subset.refl _)

end

namespace Furnace

variable (L : Furnace K) {B : Badges} {z z' : Zoom}

theorem same_mill (h : ∀ i ∈ B, z i = z' i) :
    Mill.Agrees B (L.mill z) (L.mill z') := by
  have g : Book.Agrees B (L.b.zoom z) (L.b.zoom z') :=
    (Book.Agrees.refl ..).pull (zoomTakes B z)
      (fun _ s => Badges.withZoom_congr (fun i hi => h i (s hi)))
  let pair := fun Y : K => bip Y Y
  have x (j) (hj : j ∈ B.powerset) :
      (L.torch z j).carrier = (L.torch z' j).carrier :=
    congrArg (fun Y => (L.source (pair Y)).carrier) (g.obj (Finset.mem_powerset.mp hj))
  refine ⟨g, tensorBook.agrees x, ?_⟩
  intro H s j hj
  have y := congrArg pair (g.obj (Finset.mem_powerset.mp (s hj)))
  refine make_local (f := fun i => (L.torch z i).val) (f' := fun i => (L.torch z' i).val)
    hj (fun i hi => x i (s hi)) y ?_
  exact (show ∀ U V, U = V → ArrowEq (L.source U).val (L.source V).val from by
    rintro U _ rfl; exact .rfl) _ _ y

theorem same_padded (h : ∀ i ∈ B, z i = z' i) (X : K) :
    Mill.Agrees B (L.padded z X) (L.padded z' X) := by
  have g := L.same_mill h
  refine ⟨g.base, g.carrier.tensor (Book.Agrees.refl ..), ?_⟩
  intro H s j hj
  exact arrow_pad (g.turn s j hj)
    (congrArg (fun Y => bip Y Y) (g.base.obj (Finset.mem_powerset.mp (s hj)))) rfl

theorem testSet_countable : L.testSet.Countable := by
  have : Countable (Cell Badge) :=
    (show Function.Surjective (fun x : Badges × Finset Badges =>
      Cell.mk x.1 x.2) from fun c => ⟨(c.A,c.G),rfl⟩).countable
  let extend (B : Badges) (w : B → ℕ) : Zoom :=
    fun i => if h : i ∈ B then w ⟨i,h⟩ else 0
  let f := fun t : (Σ B : Badges, B → ℕ) × Cell Badge =>
    ((L.mill (extend t.1.1 t.1.2)).cell t.2).col
  refine (Set.countable_range f).mono ?_
  rintro _ ⟨z,B,c,fit,rfl⟩
  let w : B → ℕ := fun i => z i
  have h : ∀ i ∈ B, extend B w i = z i := fun i hi => dite_eq_left hi
  exact ⟨(⟨B,w⟩,c), congrArg (fun p : Problem K _ _ => p.col) ((L.same_mill h).cell fit)⟩

end Furnace

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
