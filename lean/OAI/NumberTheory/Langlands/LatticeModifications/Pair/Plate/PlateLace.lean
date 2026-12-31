module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Resolve
import OAI.NumberTheory.Langlands.Probe.Resolved
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri

/-!
# Integer raster and lacing

A probe already kills the total cube. Its stupid filtration
therefore gives a resolution. Cohomology sends this resolution
to lacing data.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plate

open _root_.CategoryTheory DG Probe
open scoped Ac

variable {ι : Type} {d : ι → ℕ}
variable {A : DGCat.{0}} [Stable A] {E : Ac.{0}}

/-- Raster at integer coordinates. -/
public abbrev raw (p : Panel d) (H : AF A.triCat.ac E) :
    Raster p (cat ℤ d A).triCat E where
  view x := (eval_exact ℤ d A x.val).af.seq H
  edge t k j i := {
    app X := H.map (A.triCat.packMor (((Probe.panel _ _ A).map (t.diff k j i)).app X))
    natural g := by
      refine (H.map_seq _ _).symm.trans (Eq.trans ?_ (H.map_seq _ _))
      exact congrArg (fun f => H.map (A.triCat.packMor f))
        (((Probe.panel _ _ A).map _).naturality g.untri)
  }

public theorem linearShift (A : DGCat.{0}) [Stable A] (j : ℤ) :
    ∃ F : AF A.triCat.ac A.triCat.ac, ∀ z,
      Nonempty (IsoA (F z) (A.triCat.pack (A.triCat.shift (A.triCat.unpack z) j))) :=
  ⟨(A.shiftF j).exact.af, fun z =>
    let e := (A.shift z j).tri_iso.some
    ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩⟩

private theorem towerCompare (T : Tower A.triCat) (j : ℤ) :
    Nonempty (IsoA (A.triCat.pack (A.triCat.shift (T.obj 0) j)) (A.triCat.pack (T.obj j))) := by
  have h : ∀ i : ℤ, Nonempty (A.triCat.shift (T.obj 0) i ≅ T.obj i) :=
    TriCat.shift_ind (by rw [TriCat.shift_zero]; exact ⟨.refl _⟩)
      (fun i => (A.triCat.susp_shift _ _).iso_iff (T.step i))
  let e := (h j).some
  exact ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩

private theorem rowsIso {I : Type} [Finite I] (T : I → Tower A.triCat)
    (B : BiproData (fun i => A.triCat.pack ((T i).obj 0)))
    (H : AF A.triCat.ac E) (j : ℤ) :
    Nonempty (IsoA (H.sample ((tower (A.triCat.unpack B.obj)).obj j))
      (bipro (fun i => H.sample ((T i).obj j)))) := by
  obtain ⟨F,h⟩ := linearShift A j
  let e (V : Tower A.triCat) : IsoA (F (A.triCat.pack (V.obj 0))) (A.triCat.pack (V.obj j)) :=
    (h _).some.trans (towerCompare V j).some
  exact ⟨(H.iso (e (tower _)).symm).trans
    ((((F.seq H).mapBipro B).iso).trans (bipro.iso fun i => H.iso (e (T i))))⟩

private theorem patch {W : ℤ → Type*} (h : ∀ j, Nonempty (W j)) (x : W 0) :
    ∃ f : ∀ j, W j, f 0 = x :=
  ⟨fun j => if e : j = 0 then e ▸ x else (h j).some, by simp⟩

private theorem through {I J : Type} [Finite I] [Finite J] {X : I → E} {Y : J → E}
    (B : BiproData X) (B' : BiproData Y) (f : Mor B.obj B'.obj)
    (g : ∀ j i, Mor (X i) (Y j)) (h : ∀ j i, B.incl i ≫ₐ f ≫ₐ B'.proj j = g j i) :
    f ≫ₐ B'.iso.hom = B.iso.hom ≫ₐ bipro.matrix g := by
  refine B.ext_out fun i => bipro.ext_in fun j => ?_
  simp only [Mor.seq_assoc, B'.iso_hom_proj, h]
  rw [← Mor.seq_assoc, B.incl_iso_hom]
  exact (bipro.entry_matrix _ _ _).symm

variable {H : AF A.triCat.ac E} [Abel E]

private theorem lace_split {n} {I : ℕ → Type} [∀ k, Finite (I k)]
    (co : H.Cohom) (T : ∀ k, I k → Tower A.triCat)
    (B : ∀ k, BiproData (fun i => A.triCat.pack ((T k i).obj 0)))
    (f : ∀ k, Mor (B k).obj (B (k+1)).obj)
    (r : TriCat.Resolved (fun k => (f k).untri) n)
    (g : ∀ k j i, Mor (H.sample ((T k i).obj 0)) (H.sample ((T (k+1) j).obj 0)))
    (eqn : ∀ k j i, H.map ((B k).incl i ≫ₐ f k ≫ₐ (B (k+1)).proj j) = g k j i) :
    Laced n (fun k j => bipro (fun i => H.sample ((T k i).obj j)))
      (fun k => bipro.matrix (g k)) := by
  choose e he using fun k => patch (rowsIso (T k) (B k) H) (H.mapBipro (B k)).iso
  have u := Laced.of_resolved co (fun k => tower (A.triCat.unpack (B k).obj)) r
  refine u.of_iso e fun k => ?_
  rw [he, he]
  apply through (H.mapBipro (B k)) (H.mapBipro (B (k+1))) (H.map (f k)) (g k)
  intro j i
  rw [← eqn, AF.map_seq, AF.map_seq]
  rfl

private theorem leftExt {C : TriCat.{0}} {I : Type} [Fintype I]
    {X : I → C} {L Y : C} (inc : ∀ i, X i ⟶ L) (out : ∀ i, L ⟶ X i)
    (total : ∑ i, out i ≫ inc i = 𝟙 _)
    (u v : L ⟶ Y) (huv : ∀ i, inc i ≫ u = inc i ≫ v) : u = v := by
  rw [← Category.id_comp u, ← Category.id_comp v, ← total, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, huv]

public theorem raw_laced [Finite ι] {p : Panel d} (co : H.Cohom)
    (b : Budget) (t : p.Test) (X : Tower (cat ℤ d A).triCat) :
    Laced t.size (fun k j => ((raw p H).screen b).view (Panel.atTerm t k)
        ((cat ℤ d A).triCat.pack (X.obj j)))
      (fun k => (((raw p H).screen b).edge t k).app _) := by
  let T (k) (i : t.Layer k) : Tower A.triCat := {
    obj j := (tests ℤ d A (t.pt i).val).obj (X.obj j)
    step j := (X.step j).map (eval_exact _ _ _ _)
  }
  obtain ⟨L,inc,out,f,diag,off,total,entry,r⟩ :=
    resolved (d := d) (T := A) (X.obj 0) t.x.val t.i (show 0 ≤ 1 by decide)

  let B k : BiproData (fun i => A.triCat.pack ((T k i).obj 0)) := {
    obj := A.triCat.pack (L k)
    incl i := inc k i
    proj i := out k i
    diag i := diag k i
    off := off k _ _
    ext_out := by
      intro Y u v huv
      exact leftExt (inc k) (out k) (total k) u.untri v.untri huv
  }
  let g k j i := ((raw p H).edge t k j i).app ((cat ℤ d A).triCat.pack (X.obj 0))
  refine lace_split co T B (fun k => A.triCat.packMor (f k)) r g fun k j i => ?_
  have h := entry k i j
  rw [← Cube.map_delta] at h
  let U := lines (d := d) (T := A) (X.obj 0)
  change H.onTri (inc k i ≫ f k ≫ out (k+1) j) = H.onTri (U.map (t.diff k j i))
  apply congrArg H.onTri
  rw [h]
  apply congrArg U.map
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plate
