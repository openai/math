module

public import OAI.NumberTheory.Langlands.Latch
import OAI.NumberTheory.Langlands.Union
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.RelA.Rank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Reassembly of latched cuts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {C D : Ac} [Abel C] {X : C} {ι : Type}

/-- The layout consists of actual arrows on the blocks. -/
def Layout.Offers (L : Layout X ι) (V : ι → Sb X) : Prop :=
  ∃ f : Mor L.obj X, L.pack = f.asRel ∧ ∀ i, f.push (L.split.block i) = V i

variable {J : Type}

/-- One of the layouts after reassembly, permuting the list separately per block index. -/
def Layout.Blend [Measured C] (L : J → Layout X ι) (M : Layout X ι) (δ : ℝ) : Prop :=
  ∃ (V : J → ι → Sb X) (σ : ι → Equiv.Perm J) (N : J → Layout X ι) (j : J), M = N j ∧
    (∀ k, (L k).Offers (V k)) ∧ (∀ k, (N k).Offers (fun i => V (σ i k) i)) ∧
    ∀ k, (N k).defect (len C) ≤ δ

theorem Layout.Blend.defect [Measured C] {L : J → Layout X ι} {M δ} (h : Blend L M δ) :
    M.defect (len C) ≤ δ := by
  obtain ⟨_,_,_,_,rfl,_,_,hd⟩ := h
  exact hd _

namespace Panel
variable [Measured C] [Abel D] [Measured D]
variable {Ω : Type} (P : Panel Ω C D) {L : Layout X ι} {V : ι → Sb X}

private theorem offers_stamp (h : L.Offers V) :
    ∃ f : Mor (P.J L.obj) (P.J X), P.stamp L = f.push ∧
      ∀ i, f.push ((P.J.splitMap L.split).block i) = P.J.sub (V i) := by
  obtain ⟨g,hg,hV⟩ := h
  refine ⟨P.J.map g,?_, fun i => ?_⟩
  · funext; rw [stamp,hg, AF.relMap_asRel,RelA.asRel_push]
  · rw [← hV, P.exactJ.sub_push, P.exactJ.sub_block]

variable [Fintype ι]

private def piece (L : Layout X ι) (a : P.Board L) (i) :=
  P.stamp L (a ⊓ (P.J.splitMap L.split).block i)

private theorem piece_twist (e) {a} (ha : P.steady L a) (i) :
    P.piece L (P.twist L e a) i =
      ((P.gate (e i)).app X).hom.push (P.piece L a i) := by
  have h : P.twist L e a ⊓ (P.J.splitMap L.split).block i =
      P.twist L e (a ⊓ (P.J.splitMap L.split).block i) :=
    (P.splitGate_blockwise _ e).part_push ha {i}
  unfold piece
  rw [h,← P.stamp_twist_const]
  apply congrArg
  let d (_ : ι) := e i
  have hx x (h : x ∈ a ⊓ (P.J.splitMap L.split).block i) :
      (P.splitGate L.split e).hom x = (P.splitGate L.split d).hom x :=
    (P.splitGate_apply _ e i h.2).trans (P.splitGate_apply _ d i h.2).symm
  exact le_antisymm (by rintro _ ⟨x,h,rfl⟩; exact ⟨x,h,(hx x h).symm⟩)
    (by rintro _ ⟨x,h,rfl⟩; exact ⟨x,h,hx x h⟩)

private theorem piece_rk (h : L.Offers V) {a} (ha : P.steady L a) :
    ∑ i, rk (P.piece L a i) ≤ rk a := by
  obtain ⟨f,hf,-⟩ := P.offers_stamp h
  apply LE.le.trans _ (ha.len_eq (len D)).ge
  refine Finset.sum_le_sum fun i _ => ?_
  rw [piece,hf]
  exact (len D).sb_push_le ..

variable [LengthComplete D]

private theorem stamp_eq (h : L.Offers V) {a} (ha : P.steady L a) :
    P.stamp L a = ⨆ i, P.piece L a i := by
  obtain ⟨f,hf,-⟩ := P.offers_stamp h
  let gc : GaloisConnection f.push f.pull := fun _ _ => f.push_le_iff
  unfold piece
  rw [hf,←gc.l_iSup]
  rw [← Finset.sup_univ_eq_iSup, ha.sup_block]

private theorem disassemble {x y e δ} (h : L.Offers V) (hl : P.Latch L e x y δ) :
    ∃ u : ι → Sb (P.J X), (∀ i, u i ≤ P.J.sub (V i)) ∧
      gap (⨆ i, u i) x ≤ δ ∧
      gap (⨆ i, ((P.gate (e i)).app X).hom.push (u i)) y ≤ δ ∧
      rk x - δ ≤ ∑ i, rk (u i) := by
  obtain ⟨a,ha,hx,hy⟩ := hl
  refine ⟨P.piece L a,fun i => ?_, ?_, ?_, ?_⟩
  · obtain ⟨f,hf,hV⟩ := P.offers_stamp h
    rw [piece,hf,← hV]; exact f.push_mono inf_le_right
  · rw [← P.stamp_eq h ha]; exact (gap_le_rdist ..).trans hx
  · simpa only [P.stamp_eq h (P.steady_twist L e ha),P.piece_twist e ha] using hy
  · apply LE.le.trans _ (rk_iSup_le_sum _)
    rw [← P.stamp_eq h ha]
    linarith [(abs_le.mp ((abs_rk_sub_le_rdist ..).trans hx)).1]

private theorem assemble {x y e δ ε} (h : L.Offers V) (hd : L.defect (len C) ≤ δ)
    (u : ι → Sb (P.J X)) (hu : ∀ i, u i ≤ P.J.sub (V i))
    (hx : gap (⨆ i, u i) x ≤ ε)
    (hy : gap (⨆ i, ((P.gate (e i)).app X).hom.push (u i)) y ≤ ε) :
    P.Latch L e x y (rk x + δ + 2*ε - ∑ i, rk (u i)) := by
  obtain ⟨f,hf,hV⟩ := P.offers_stamp h
  let S := P.J.splitMap L.split
  let a := S.mix (fun i => f.pull (u i))
  have ha : P.steady L a := S.stable_mix _
  have hp i : P.piece L a i = u i := by
    rw [piece, hf, S.mix_inf_block, inf_comm, Mor.push_inf_pull, hV, inf_eq_right.mpr (hu i)]
  have hg : gap (P.stamp L a) x ≤ ε := by
    simpa only [P.stamp_eq h ha,hp]
  have ht : gap (P.stamp L (P.twist L e a)) y ≤ ε := by
    simpa only [P.stamp_eq h (P.steady_twist L e ha),P.piece_twist e ha,hp]
  have hr : ∑ i, rk (u i) ≤ rk a := by simpa only [hp] using P.piece_rk h ha
  have hs : -δ ≤ rk (P.stamp L a) - rk a :=
    (abs_le.mp (((P.J.relMap L.pack).push_change (len D) a).trans
      ((P.scales_J.defect_eq _).le.trans hd))).1
  refine ⟨a,ha,?_,ht.trans ?_⟩
  · change gap _ _ + gap x (P.stamp L a) ≤ _
    unfold gap at hg ⊢
    rw [inf_comm x]
    linarith
  · unfold gap at hg
    linarith [show rk (P.stamp L a ⊓ x) ≤ rk x from rk_mono inf_le_right]

omit [Fintype ι] in
private theorem across {F : Type*} [CompleteLattice F] [Ranked F] [Fintype J] [Nonempty J]
    (u : J → ι → F) {x : F} {ε : ℝ} (h : ∀ j, gap (⨆ i, u j i) x ≤ ε) (f : ι → J) :
    gap (⨆ i, u (f i) i) x ≤ Fintype.card J * ε := by
  have h' : gap (⨆ j, ⨆ i, u j i) (⨆ _ : J, x) ≤ ∑ _ : J, ε :=
    (gap_iSup ..).trans (Finset.sum_le_sum fun j _ => h j)
  have he : (⨆ i, u (f i) i) ≤ ⨆ j, ⨆ i, u j i := iSup_le fun i => le_iSup_of_le (f i) (le_iSup (u (f i)) i)
  apply (gap_mono_left he _).trans
  simpa using h'

theorem latch_blend [Fintype J] {L : J → Layout X ι} {M δ ε x y e}
    (h : Layout.Blend L M δ) (hl : ∀ j, P.Latch (L j) e x y ε) :
    P.Latch M e x y (Fintype.card J * (δ + (2 * Fintype.card J + 1 : ℝ) * ε)) := by
  obtain ⟨V,σ,N,j,rfl,hL,hN,hd⟩ := h
  have : Nonempty J := ⟨j⟩
  choose u hu hx hy hr using fun k => P.disassemble (hL k) (hl k)
  let n : ℝ := Fintype.card J
  let fee (k : J) := rk x + δ + 2 * (n * ε) - ∑ i, rk (u (σ i k) i)
  have hfee k : P.Latch (N k) e x y (fee k) :=
    P.assemble (hN k) (hd k) (fun i => u (σ i k) i) (fun _ => hu _ _)
      (across u hx _) (across (fun k i => ((P.gate (e i)).app X).hom.push (u k i)) hy _)
  apply (hfee j).mono
  apply (Finset.single_le_sum (f := fee) (fun i _ => (hfee i).nonneg) (Finset.mem_univ j)).trans
  unfold fee
  rw [Finset.sum_sub_distrib]
  have hlow : (∑ _ : J, (rk x - ε)) ≤ ∑ k, ∑ i, rk (u (σ i k) i) := calc
    _ ≤ ∑ k, ∑ i, rk (u k i) := Finset.sum_le_sum fun _ _ => hr _
    _ = _ := by
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp (σ i) (fun k => rk (u k i))).symm
  apply (sub_le_sub_left hlow _).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n]
  exact le_of_eq (by ring)

end Panel
end OAI.NumberTheory.Langlands
