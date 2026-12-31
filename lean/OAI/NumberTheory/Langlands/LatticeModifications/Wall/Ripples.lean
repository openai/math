module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lace
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
import OAI.NumberTheory.Langlands.AG.GD.Pixel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Lace via a finite palette of tiles

Find some stable open recognized simultaneously by cuts in all
the given classes. Remove it, recurse on the complement.

To synchronize cuts, initially cut independently at *slightly*
smaller budgets, shrinking the common open repeatedly. Then use
the same last cut (in varying multiples) to finalize all budgets.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open LinearAlgebra.Langlands
open AG GD Space TopologicalSpace Set

variable {k : Type} [Field k] {X : Space k} {G : GD X} {B : Type}

lemma notch {r : EPicR G} {U} (h : r.Shade U) :
    ∃ n : Notch G, n.Valid ∧ n.cls = r ∧ n.sec.nonvanishing = U := by
  obtain ⟨m,p,_,e,L,rfl,s,inv,eq⟩ := h
  refine ⟨⟨L,s,(m:ℝ)⁻¹⟩,⟨inv_pos.mpr (Nat.cast_pos.mpr p),
    ⟨(m:ℚ)⁻¹,by simp⟩, inv⟩, ?_,eq⟩
  change (m:ℝ)⁻¹ • RealCoeff.of L.cls = _
  rw [← e,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr p.ne')]

variable [TileAPI k]

lemma shaves (base : G.TileBase) {r b} (h : G.Tile r) (t : G.Tile b) :
    ∃ q : ℚ, 0 < q ∧ G.Tile (r - q • b) := by
  obtain ⟨a,p,e⟩ := PointedCone.exists_small_mem_algInterior (h.positive base) (-b)
  obtain ⟨q,qp,qa⟩ := exists_rat_btwn p
  refine ⟨q,by exact_mod_cast qp,h.tiled.tile base (h.rational.sub (t.rational.smul q)) ?_⟩
  have w := PointedCone.add_mem_algInterior e
    (G.weak.smul_mem (sub_nonneg.mpr qa.le) (GD.positive_weak (t.positive base)))
  rw [smul_neg,sub_smul,Rat.cast_smul_eq_qsmul] at w
  convert w using 1
  abel

lemma smaller (base : G.TileBase) {r} (h : G.Tile r)
    {U} (s : G.Stable U) (o : IsOpen U) (n : U.Nonempty) :
    ∃ W ⊆ U, W.Nonempty ∧ r.Shade W := by
  obtain ⟨W,shade,sub,reach⟩ := h.cover base s o
  refine ⟨W,sub,?_,shade⟩
  by_contra! e
  have empty : G.hull W ⊆ ∅ := hull_min e.subset isClosed_empty G.stable_empty
  exact (n.mono (reach.trans empty)).ne_empty rfl

private lemma synchronized [Finite B] (base : G.TileBase) (tile : G.Tiled)
    {r : B → EPicR G} (h : ∀ i, G.Tile (r i)) :
    ∃ W, IsOpen W ∧ G.Stable W ∧ (∀ _ : X.Pt, W.Nonempty) ∧
      ∀ i, (r i).Shade W := by
  cases isEmpty_or_nonempty X.Pt
  · exact ⟨∅,isOpen_empty,G.stable_empty, isEmptyElim,
      fun i => .empty (h i).rational⟩
  obtain ⟨b,t⟩ := tile
  choose q p bud using fun i => shaves base (h i) t
  classical
  let := Fintype.ofFinite B
  have aux (c : Finset B) :
      ∃ U, IsOpen U ∧ G.Stable U ∧ U.Nonempty ∧
        ∀ i ∈ c, ∃ V, (r i - q i • b).Shade V ∧ U ⊆ V := by
    induction c using Finset.induction with
    | empty => exact ⟨_,isOpen_univ,G.stable_univ,univ_nonempty,by simp⟩
    | @insert i c _ ih =>
      obtain ⟨U,o,s,n,e⟩ := ih
      obtain ⟨W,sub,k,sh⟩ := smaller base (bud i) s o n
      refine ⟨W,sh.isOpen,sh.stable,k, fun j m => ?_⟩
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨_,sh,Subset.rfl⟩
      · obtain ⟨V,s,t⟩ := e j m
        exact ⟨V,s,sub.trans t⟩
  obtain ⟨U,o,s,n,e⟩ := aux Finset.univ
  obtain ⟨W,sub,k,sh⟩ := smaller base t s o n
  refine ⟨W,sh.isOpen,sh.stable,fun _ => k, fun i => ?_⟩
  obtain ⟨V,s,t⟩ := e i (Finset.mem_univ i)
  have both := s.add (sh.smul (p i))
  rwa [sub_add_cancel,inter_eq_self_of_subset_right (sub.trans t)] at both

namespace Ripples
variable (l : B → EPicR G)
def Flows (s t : Pixel G) : Prop :=
  t ≤ s ∧ (s ≤ t → s.set = ∅) ∧
    ∀ b, (EPicR.pull s.map (l b)).Shade (ptMap s.inc ⁻¹' t.setᶜ)

variable [Finite B] [ChartDimAPI k] {l}

lemma flows (base : G.TileBase) (tile : G.Tiled) (h : ∀ b, G.Tile (l b)) (s : Pixel G) :
    ∃ t, Flows l s t := by
  obtain ⟨W,o,st,ne,sh⟩ := synchronized
    (base.red s.stable s.closed.isLocallyClosed) (tile.red base s.stable s.closed)
    (fun b => (h b).red base s.stable s.closed)
  have closed := base.obj.red_closed s.closed
  let t : Pixel G := ⟨_,closed.universallyClosed.isClosedMap _ o.isClosed_compl,
    (base.cart_red s.stable s.closed.isLocallyClosed).image st.compl⟩
  have eq : ptMap s.inc ⁻¹' t.setᶜ = W := by
    rw [preimage_compl]
    exact (congrArg (·ᶜ) (preimage_image_eq _ closed.pt.injective)).trans (compl_compl _)
  refine ⟨t,?_,?_,by rw [eq]; exact sh⟩
  · change ptMap s.inc '' _ ⊆ s.set
    rintro _ ⟨x,-,rfl⟩
    exact s.mem x
  · intro h
    rw [← s.range]
    by_contra! e
    obtain ⟨_,x,-⟩ := e
    obtain ⟨y,c⟩ := ne x
    rw [← eq] at c
    exact c (Pixel.le_iff.mp h (s.mem y))
public theorem lace (base : G.TileBase) (tile : G.Tiled) (h : ∀ b, G.Tile (l b)) :
    ∃ (n : ℕ) (a : Lace G B (Fin (n+1))), a.Valid ∧ a.horiz = l := by
  choose f k using flows base tile h
  let s (n : ℕ) := f^[n] ⊤
  have q (n) : Flows l (s n) (s (n+1)) := by
    rw [show s (n+1) = f (s n) from Function.iterate_succ_apply' ..]
    exact k _
  have mono : Antitone s := antitone_nat_of_succ_le fun i => (q i).1
  let st (n) : Closeds X.Pt := ⟨_,(s n).closed⟩
  have := base.obj.noetherian
  obtain ⟨_,⟨n,rfl⟩,low⟩ := (wellFounded_lt (α := Closeds X.Pt)).has_min _ (range_nonempty st)
  have hle : s n ≤ s (n+1) := by
    by_contra h
    exact low _ (mem_range_self (n+1)) ⟨(q n).1,h⟩
  have empty := (q n).2.1 hle
  choose g valid cl nz using fun b (i : Fin (n+1)) => notch ((q i).2.2 b)
  let a : Lace G B (Fin (n+1)) := ⟨fun i => (s i).set,l,g⟩
  refine ⟨n,a, ⟨fun i => (s i).closed,fun i => (s i).stable,fun x => ⟨0,trivial⟩,
    fun i j e => mono (show i.val ≤ j.val from e),valid,cl,fun b i => ?_⟩, rfl⟩
  refine (nz b i).trans (Set.ext fun x => ?_)
  change ptMap (s i).inc x ∉ (s (i.val+1)).set ↔
    ptMap (s i).inc x ∈ (s i).set ∧
      ∀ j : Fin (n+1), i.val < j.val → ptMap (s i).inc x ∉ (s j).set
  refine ⟨fun z => ⟨(s i).mem _, fun j e m => z (Pixel.le_iff.mp (mono e) m)⟩, ?_⟩
  rintro ⟨m,z⟩
  have e : i.val ≠ n := by
    rintro q
    exact notMem_empty _ ((q.symm ▸ empty : (s i).set = ∅).subset m)
  exact z ⟨i.val+1,by omega⟩ (Nat.lt_succ_self _)

end Ripples
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
