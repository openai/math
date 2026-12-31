module

public import OAI.NumberTheory.Langlands.DG.Discrete
public import OAI.NumberTheory.Langlands.DG.OrdinaryJ
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.Price.Vertex.VertexDef
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Cuts.LayerCut
import OAI.NumberTheory.Langlands.Price.SumPrice.LayerComplete
import OAI.NumberTheory.Langlands.Price.VertexSharp
import OAI.NumberTheory.Langlands.Price.SumPrice.VertexSum
import OAI.NumberTheory.Langlands.DG.PointOrth
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Vertex theorem for nonpositive indexing
-/

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits DG
open scoped ZeroObject

variable {D : DGCat.{0}} [Stable D]

public theorem vertex_nonpos [Deformation] {K : DGCat.{0}} [Fintype K.Obj]
    (n : K.Nonpos)
    (P : Price D.triCat) (c : P.Complete)
    (k α : K.Obj → ℝ) (lo hi : ℝ) (hk : ∀ i, 0 < k i)
    (ha : ∀ i, α i ∈ Set.Icc lo hi) (hw : hi-lo ∈ Set.Ico 0 1) :
    ∃ Q : Price (K ⇉ D).triCat,
      Q.Vertex (D := fun _ => D.triCat) (fun _ => P) (fun i => (vert D i).h)
        k α lo hi := by
  let m := (lo+hi)/2
  have sp : ∃ Q : Price (K ⇉ D).triCat,
      Q.SumPrice (D := fun _ => D.triCat) (fun i => P.scale (k i) m)
        (fun i => (vert D i).h) := by
    apply exists_sumPrice _ _ (fun i => (vert D i).exact)
    · intro p X Y a b
      exact P.diagram_orth n (fun i => (P.scale_high ..).mp (a i))
        (fun i => (P.scale_low ..).mp (b i))
    · intro p X
      obtain ⟨A,B,a,b,t⟩ := P.diagram_cut n (p-m) X
      exact ⟨A,B,fun i => (P.scale_high ..).mpr (a i),fun i => (P.scale_low ..).mpr (b i),t⟩
  obtain ⟨_,s⟩ := sp
  exact s.exists_vertex (s.pointwise_complete (fun i => c.scale (hk i) _)) hk ha hw
    (fun h X => ⟨h.mass_ge X,h.mass_le X⟩)

/-- Insertion lifts with prescribed vertex components. -/
public theorem ordinary_insertion {J : Type} [Category.{0} J]
    (h : ∀ x y : J, (x ⟶ y) → (y ⟶ x) → x = y) (i : (ordinary J).Obj) :
    ∃ F : Enh D (ordinary J ⇉ D), DG.Exact F.h ∧
      ((vert D i).post D.bar).obj F = (DG.Strict.id D).enh ∧
      ∀ X j, j ≠ i → IsZero ((F.ob X).ob j) := by
  classical
  let y (j : (ordinary J).Obj) : Enh D D :=
    if j = i then (DG.Strict.id D).enh else 0
  obtain ⟨G,e⟩ := ordinary.realize h y
  let F := (swapDiag _ _ _).obj G.enh
  have t j : ((vert D j).post D.bar).obj F = y j :=
    (post_vert_swap_obj G.enh j).trans (congrFun e j)
  refine ⟨F, F.exact, by simpa [y] using t i, ?_⟩
  intro X j n
  have z : IsZero (((vert D j).post D.bar).obj F) := by rw [t]; simp [y,n,isZero_zero]
  have z' := (vert D X).exact.isZero z
  exact z'

end OAI.NumberTheory.Langlands.Price
