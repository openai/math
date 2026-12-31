module

public import OAI.NumberTheory.Langlands.Price.VertexQuiver.VertexAPI
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
public import OAI.NumberTheory.Langlands.Price.RelationDef
public import OAI.NumberTheory.Langlands.Price.MapBounded
import OAI.NumberTheory.Langlands.Price.SumPrice.VertexSum
import OAI.NumberTheory.Langlands.Price.VertexSharp
import OAI.NumberTheory.Langlands.CastSummit
import OAI.NumberTheory.Langlands.Price.SeqConv
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Vertex-weighted prices for a quiver
-/

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory DG Filter Topology

section Pair

variable {C D C' D' : TriCat} {P : Price C} {Q : Price D} {P' : Price C'} {Q' : Price D'}
  {L : C' ⥤ C} {M : D' ⥤ D}
  {A : Type*} [Category* A] [Preadditive A] {F : C ⥤ A} {G : D ⥤ A}

public lemma MapBounded.tendsto_zero (h : P'.MapBounded P L) {ι : Type*} {X : ι → C'}
    {l : Filter ι} (t : Tendsto (fun i => P'.mass (X i)) l (𝓝 0)) :
    Tendsto (fun i => P.mass (L.obj (X i))) l (𝓝 0) :=
  squeeze_zero (fun i => P.mass_nonneg _) (fun i => h.mass.choose_spec (X i))
    (by simpa using t.const_mul h.mass.choose)

public lemma PairNull.pre (h : P.PairNull Q F G)
    (a : P'.MapBounded P L) (b : Q'.MapBounded Q M) :
    P'.PairNull Q' (L ⋙ F) (M ⋙ G) where
  left X f Y w t := h.left (X := fun i => L.obj (X i)) (fun i => L.map (f i)) (M.obj Y)
    (w.map a.phase.choose_spec) (a.tendsto_zero t)
  right Y g X w t := h.right (Y := fun i => M.obj (Y i)) (fun i => M.map (g i)) (L.obj X)
    (w.map b.phase.choose_spec) (b.tendsto_zero t)

end Pair

variable {D : DGCat.{0}} [Stable D]

public lemma Complete.pairNull {P : Price D.triCat} (h : P.Complete) :
    P.PairNull P (𝟭 _) (𝟭 _) where
  left {X} f Y w t := by
    have z : seq.IsNull (seq.mk X f) := h.directComplete.isNull ⟨w,t⟩
    have b := seq.contract_iff_delta.mp (seq.isNull_iff_contract.mp z Y)
    change Function.Bijective (fun p : ∀ i, X i ⟶ Y =>
      fun i => p i - (seq.mk X f).step i ≫ p (i+1)) at b
    simp_rw [seq.mk_step] at b
    exact b
  right {Y} g X w t := by
    have z : twr.IsNull (twr.mk Y g) := h.inverseComplete.isNull ⟨w,t⟩
    have b := twr.contract_iff_delta.mp (twr.isNull_iff_contract.mp z X)
    change Function.Bijective (fun p : ∀ i, X ⟶ Y i =>
      fun i => p i - p (i+1) ≫ (twr.mk Y g).back i) at b
    simp_rw [twr.mk_back] at b
    exact b

lemma exists_display_equivalence {C E : TriCat} {H : C ⥤ E} [H.IsEquivalence]
    {Q : Price E} (ex : TriCat.Exact H) (c : Q.Complete) :
    ∃ P, Display P Q H ∧ P.Complete := by
  have u := (Q.restricts_equivalence ex).display
  exact ⟨_,u,u.complete c⟩

lemma subworld_case {C : TriCat} (S : TriCat.Subworld C) (h : ∀ X, S.prop X) :
    S.inc.IsEquivalence ∧ (S.lift (𝟭 C) h).IsEquivalence := by
  let e : C ≌ S.cat := CategoryTheory.Equivalence.mk _ _
    (show (𝟭 C) ≅ (S.lift (𝟭 C) h ⋙ S.inc) from .refl _) (.refl _)
  exact ⟨e.isEquivalence_inverse, e.isEquivalence_functor⟩

variable (G : DG.Graph) [Fintype G.Obj]

lemma quiver_pointwise (Q : G.Obj → Price D.triCat)
    (c : ∀ i, (Q i).Complete)
    (k : ∀ ⦃i j⦄, G.edge i j → (Q i).PairBound (Q j) (𝟭 _) (𝟭 _) 0) :
    ∃ P : Price (G.shape ⤇ D).triCat, P.Complete ∧
      P.SumPrice (D := fun _ => D.triCat) Q (fun i => (vert (K := G.shape) D i).h) := by
  let R : Cast G D := ⟨fun _ => .top _⟩
  have r (i) : ∃ W, Display W (Q i) (R.atVtx i).inc ∧ W.Complete := by
    have := (subworld_case (R.atVtx i) (fun _ => trivial)).1
    exact exists_display_equivalence (R.atVtx i).exact (c i)
  choose W d cw using r
  have w : R.Compatible W :=
    fun i j a _ _ _ x y => k a ((d i).high x) ((d j).low y)
  have n : R.Cross W := by
    intro i j _
    have v : (Q i).PairNull (Q j) (𝟭 _) (𝟭 _) :=
      ⟨(c i).pairNull.left,(c j).pairNull.right⟩
    exact v.pre (d i).mapBounded (d j).mapBounded
  obtain ⟨_,s⟩ := R.exists_pointwise w
  have z : ∀ X, R.all.prop X := fun _ _ => trivial
  have := (subworld_case R.all z).2
  obtain ⟨P,t,cp⟩ := exists_display_equivalence (R.all.exact_lift (TriCat.exact_id _) z)
    (Cast.complete s cw n)
  refine ⟨P,cp, ⟨fun i => (vert (K := G.shape) D i).exact,?_,?_,?_⟩⟩
  · exact fun _ _ => t.high_iff.symm.trans (s.high.trans (forall_congr' fun i =>
      (d i).high_iff.symm))
  · exact fun _ _ => t.low_iff.symm.trans (s.low.trans (forall_congr' fun i =>
      (d i).low_iff.symm))
  · intro X
    rw [← t.charge,s.charge]
    exact Finset.sum_congr rfl (fun i _ => ((d i).charge _).symm)

public theorem vertexQuiver [Deformation] : VertexQuiver where
  exists_price G _ D _ _ Q k α lo hi c hk ha hw := by
    let W i := Q.scale (k i) ((lo+hi)/2)
    have cw (i) : (W i).Complete := c.scale (hk i) _
    obtain ⟨_,cp,s⟩ := quiver_pointwise G W cw (fun _ _ _ _ _ _ x y => by
      rw [sub_zero] at y
      exact Q.orth ((Q.scale_high ..).mp x) ((Q.scale_low ..).mp y))
    exact s.exists_vertex cp hk ha hw (fun h X => ⟨h.mass_ge X,h.mass_le X⟩)

end OAI.NumberTheory.Langlands.Price
