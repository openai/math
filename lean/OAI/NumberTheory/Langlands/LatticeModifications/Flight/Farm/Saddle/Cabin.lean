module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm.Saddle
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Width geometry for saddle estimates

Boxes and margins uniform in large fixed n. The bank checks ask for
a plain multiplier-side word, obtained by taking the principal
part: this will permit returning to the actual frozen multiplier by
a single insertion.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm.Saddle

open Supply PIT Filter

variable {I : Type} {M : Machine I} {b : Farm M} {n : ℕ}
variable {s : Saddle b n} {R δ : ℝ} {i : I}

structure Cabin (s : Saddle b n) (i : I) (R δ : ℝ) extends s.Placed i where
  delta : 0 ≤ b.x - b.c
  z : TestWord b.F (b.st.K i) R (s.Z i) (b.mark i)
  finalInside : (b.mark i).word ⊆ b.frozen.w i
  height : 0 ≤ (s.C i).width
  warm : Margin b.F δ (s.C i)
  panel : Tokens
  natural : Principal (s.C i) panel

lemma Zwidth (p : s.Placed i) : (s.Z i).width = (b.x - b.c) + (s.C i).width := by
  rw [Z, Tokens.width_union p.gap, p.widthA]

namespace Cabin

variable (c : s.Cabin i R δ)

include c

lemma box {U : Tokens} (sub : U ⊆ s.Z i)
    (lo : 0 ≤ U.width) (hi : U.width ≤ (s.Z i).width) :
    Box b.F (b.st.K i) R U := by
  refine ⟨sub.trans c.z.valid,c.z.fits.mono sub,?_,lo,?_⟩
  · exact fun x h => le_antisymm ((hi x).trans (c.z.supp x h).le) (lo x)
  · exact fun x => (Rat.cast_le.mpr (hi x)).trans (c.z.bound x)

lemma a : Box b.F (b.st.K i) R (s.A i) :=
  c.box Finset.subset_union_left (by rw [c.widthA]; exact c.delta)
    (by rw [c.widthA, Zwidth c.toPlaced]; exact le_add_of_nonneg_right c.height)

lemma below :
    (b.st.K i).Before (s.bank i).union (b.mark i).word := by
  have d := c.spareB.mono c.slowBank c.finalInside
  apply c.z.marked.before.mono _ (by rfl)
  exact fun x h => Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (c.slowBank h)), Finset.disjoint_left.mp d h⟩

lemma w (j : Fin n) : TestWord b.F (b.st.K i) R (s.W i j) ((s.bank i).mark j) :=
  ⟨c.box (Finset.union_subset_union (by rfl) (c.wordC j)) (by rw [c.widthW]; exact c.delta)
      (by rw [c.widthW, Zwidth c.toPlaced]; exact le_add_of_nonneg_right c.height),
    c.stamp j,(c.slot j).1⟩

lemma faceTest {U}
    (sub : U ⊆ s.C i) (head : (b.mark i).word ⊆ U) (wid : U.width = (s.C i).width) :
    TestWord b.F (b.st.K i) R U (b.mark i) := by
  have l : U ⊆ s.Z i := sub.trans Finset.subset_union_right
  exact ⟨c.box l (wid.symm ▸ c.height)
    (by rw [wid, Zwidth c.toPlaced]; exact le_add_of_nonneg_left c.delta),
    c.z.marked.mono l head,c.z.slots⟩

lemma y (j : Fin n) : TestWord b.F (b.st.K i) R (s.Y i j) (b.mark i) := by
  refine c.faceTest Finset.sdiff_subset ?_ ?_
  · rw [← c.finalY j]
    exact c.finalInside.trans Finset.subset_union_right
  · erw [Y, Tokens.width_sdiff (c.wordC j), Bank.word, Marker.width, sub_zero]

lemma hasMarker (m : Marker) (h : m.word ⊆ s.C i) : m.word ⊆ c.panel := by
  intro x hx
  have a := h hx
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hx
  exact c.natural.marks _ a _ _ rfl

lemma panelTest : TestWord b.F (b.st.K i) R c.panel (b.mark i) :=
  c.faceTest c.natural.subset (c.hasMarker _ (c.finalInside.trans Finset.subset_union_right))
    c.natural.width

lemma fit : (s.bank i).Fits (b.st.K i) c.panel (b.mark i) :=
  ⟨c.rate.1.trans c.z.slots.symm, Bank.union_subset fun j => c.hasMarker _ (c.wordC j), c.below⟩

lemma margin : Margin b.F δ c.panel := by
  unfold Margin Tokens.widthR
  rw [c.natural.width]
  exact c.warm

def net (c : s.Cabin i R δ) := s.A i ∪ c.panel
def extra (c : s.Cabin i R δ) := s.C i \ c.panel

lemma pair : c.net ∪ c.extra = s.Z i ∧ Disjoint c.net c.extra := by
  refine ⟨?_, Finset.disjoint_union_left.mpr
    ⟨c.gap.mono_right Finset.sdiff_subset,disjoint_sdiff_self_right⟩⟩
  rw [net, extra, Z, Finset.union_assoc, Finset.union_sdiff_of_subset c.natural.subset]

lemma netTest : TestWord b.F (b.st.K i) R c.net (b.mark i) := by
  have width : c.net.width = (s.Z i).width := by
    rw [net, Z, Tokens.width_union c.gap, Tokens.width_union (c.gap.mono_right c.natural.subset),
      c.natural.width]
  have sub : c.net ⊆ s.Z i := c.pair.1 ▸ Finset.subset_union_left
  exact ⟨c.box sub (width.symm ▸ (show 0 ≤ (s.Z i).width from c.z.nonneg)) width.le,
    c.z.marked.mono sub (c.panelTest.marked.subset.trans Finset.subset_union_right), c.z.slots⟩

lemma radiate :
    Box b.F (b.st.K i) R c.extra ∧ (b.st.K i).Before c.extra (b.mark i).word := by
  have sub : c.extra ⊆ s.Z i := c.pair.1 ▸ Finset.subset_union_right
  have width : c.extra.width = 0 := by
    rw [extra, Tokens.width_sdiff c.natural.subset, c.natural.width, sub_self]
  refine ⟨c.box sub width.ge (by rw [width]; exact c.z.nonneg),
    c.z.marked.before.mono ?_ (by rfl)⟩
  intro x hx
  exact Finset.mem_sdiff.mpr ⟨sub hx, fun a => Finset.disjoint_left.mp c.pair.2
    (c.netTest.marked.subset a) hx⟩

end Cabin

lemma Ripe.widthW (h : s.Ripe) (j) :
    HasWidth b.U b.F (fun i => s.W i j) (b.x - b.c) :=
  (Approaches.const h.fair.delta.1).congr (h.placed.mono fun _ p => (p.widthW j).symm)

lemma Ripe.widthC (h : s.Ripe) : HasWidth b.U b.F s.C b.c := by
  have a := (Approaches.const (h.fair.weather.1.sub h.fair.frozenWidth.supports)).add
    h.fair.frozenWidth
  rw [sub_add_cancel] at a
  apply a.congr
  filter_upwards [h.placed] with i p
  rw [C, Tokens.width_union p.spareB, p.widthB]

lemma Ripe.widthY (h : s.Ripe) (j) :
    HasWidth b.U b.F (fun i => s.Y i j) b.c := by
  apply h.widthC.congr
  filter_upwards [h.placed] with i p
  erw [Y, Tokens.width_sdiff (p.wordC j), Bank.word, Marker.width, sub_zero]

lemma Ripe.widthZ (h : s.Ripe) : HasWidth b.U b.F s.Z b.x := by
  have a := (Approaches.const h.fair.delta.1).add h.widthC
  rw [sub_add_cancel] at a
  exact a.congr (h.placed.mono fun _ p => (Zwidth p).symm)

lemma Ripe.bounds (h : s.Ripe)
    (hi : ∀ x ∈ b.F, (b.x x : ℝ) < R) (hr : 0 ≤ R) :
    ∀ᶠ i in b.U.f, ∀ x, (s.Z i).widthR x ≤ R := by
  have here (x : Col) (hx : x ∈ b.F) : ∀ᶠ i in b.U.f, (s.Z i).widthR x ≤ R :=
    ((Rat.continuous_coe_real.tendsto _).comp
      ((tendsto_pi_nhds.mp h.widthZ.tendsto) x)).eventually (ge_mem_nhds (hi x hx))
  filter_upwards [(eventually_all_finset b.F).mpr here,h.widthZ.current] with i a u
  intro x
  by_cases hx : x ∈ b.F
  · exact a x hx
  · simpa [Tokens.widthR,u x hx]

lemma Ripe.late (h : s.Ripe) :
    ∀ᶠ i in b.U.f, (b.st.K i).Marked (s.Z i) (b.mark i) := by
  have tail := h.fair.finalMark.later _ h.fair.frozenSpare
    (h.fair.frozenAllowed.valid.mono fun _ v => Finset.sdiff_subset.trans v)
  filter_upwards [h.fair.finalMark.later _ h.usage.spare h.usage.valid, tail, h.fair.frozenMark]
    with i e d a
  rw [← s.finalZ, Finset.union_comm]
  exact (Kit.Marked.union ⟨a,d⟩ e)

def Spacious (b : Farm M) (R δ : ℝ) :=
  ∀ {n} (s : Saddle b n), s.Ripe → ∀ᶠ i in b.U.f, Nonempty (s.Cabin i R δ)

lemma spacious (fair : b.Fair) : ∃ R δ, 0 < δ ∧ Spacious b R δ := by
  let u := b.F.sup' fair.active (fun x => (b.x x : ℝ))
  have hi x (hx : x ∈ b.F) : (b.x x : ℝ) < max 0 (u+1) :=
    lt_of_lt_of_le (lt_add_of_le_of_pos
      (b.F.le_sup' (fun y => (b.x y : ℝ)) hx) one_pos)
      (le_max_right _ _)
  let warm := b.F.filter (fun x => 0 < b.c x)
  have hw : warm.Nonempty := by
    obtain ⟨x,hx⟩ := fair.active
    obtain ⟨k,hk,p⟩ := fair.weather.2.2 _ (Finset.mem_image_of_mem Prod.fst hx)
    exact ⟨_,Finset.mem_filter.mpr ⟨hk,p⟩⟩
  let δ := warm.inf' hw (fun x => (b.c x : ℝ))
  have hp : 0 < δ := (Finset.lt_inf'_iff _).mpr
    fun _ h => Rat.cast_pos.mpr (Finset.mem_filter.mp h).2
  refine ⟨max 0 (u+1),δ,hp,?_⟩
  intro n s h
  have z := h.usage.toAllowed.union fair.frozenAllowed
  have pos : 0 ≤ b.x := fair.weather.2.1.trans (sub_nonneg.mp fair.delta.2)
  filter_upwards [h.placed,z.valid,z.fits,h.widthZ.current,h.widthZ.le,
      h.bounds hi (le_max_left _ _),h.late,fair.finalMark.valid,fair.frozenMark,
      h.widthC.le]
    with i placed valid fits supp lo hi mark marker inside width
  rw [s.finalZ] at valid fits
  have high := fair.weather.2.1.trans width
  obtain ⟨P,p⟩ := Tokens.has_principal high
  refine ⟨placed,fair.delta.2,
    ⟨⟨valid,fits,supp,pos.trans lo,hi⟩,mark,marker.1.1⟩,inside,high,?_,P,p⟩
  intro t ht
  obtain ⟨k,hk,g⟩ := fair.weather.2.2 _ ht
  have hδ : δ ≤ b.c (t,k) :=
    warm.inf'_le _ (Finset.mem_filter.mpr ⟨hk,g⟩)
  exact ⟨k,hk,hδ.trans (Rat.cast_le.mpr (width _))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm.Saddle
