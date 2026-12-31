module

public import OAI.NumberTheory.Langlands.Layout.Align
public import OAI.NumberTheory.Langlands.GradeRank
public import OAI.NumberTheory.Langlands.LayoutImage
import OAI.NumberTheory.Langlands.LayoutBipro
import OAI.NumberTheory.Langlands.BiproConcrete
import Mathlib.Tactic.Linarith

/-!
# Copying layouts through finite gradings

Transport rules, and an image criterion: if the associated graded of each source
image meets the corresponding target image in enough length (spanning collectively
up to small codimension), then copying holds at low cost between low-defect layouts.

To prove this we extend the source layout, using a graded subobject of its packing
source, by pulling the filtration back blockwise. This does not assume the original
packing was total. The new packing after grading can have arbitrarily high defect,
but its multiple-value part still has small length. So if enough of the graded images
are known to span, the extension has low defect.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace Grading

variable [Fintype ι] [LinearOrder ι]

section rules

variable {G : Grading X Y ι} {ℓ : Length C ℝ} {L L' : Layout X κ} {M M' : Layout Y κ}
  {δ ε : ℝ}

namespace Copies

theorem nonneg (h : G.Copies ℓ L M ε) : 0 ≤ ε := by
  obtain ⟨_, _, _, _, _, _, _, _, ha, _⟩ := h
  exact ha.nonneg

theorem mono (h : G.Copies ℓ L M ε) (he : ε ≤ δ) : G.Copies ℓ L M δ := by
  obtain ⟨_, _, _, _, _, _, hb, hd, ha, ha'⟩ := h
  exact ⟨_, _, _, _, _, _, hb, hd.trans he, ha.mono he, ha'.mono he⟩


theorem map {μ : Type*} (h : G.Copies ℓ L M ε) (f : κ → μ) :
    G.Copies ℓ (L.map f) (M.map f) ε := by
  obtain ⟨_, _, _, _, _, _, hb, hd, ha, ha'⟩ := h
  exact ⟨_, _, _, _, _, _, hb.map f, hd, ha.map f, ha'.map f⟩

theorem aligns (h : G.Copies ℓ L M ε) (hl : L.Aligns ℓ L' δ) (hm : M.Aligns ℓ M' δ) :
    G.Copies ℓ L' M' (ε + δ) := by
  rw [add_comm]
  obtain ⟨_, _, _, _, _, _, hb, hd, ha, ha'⟩ := h
  exact ⟨_, _, _, _, _, _, hb, hd.trans (le_add_of_nonneg_left hl.nonneg),
    hl.symm.trans ha, hm.symm.trans ha'⟩

theorem aligns_left (h : G.Copies ℓ L M ε) (hl : L.Aligns ℓ L' δ) :
    G.Copies ℓ L' M (ε + δ) :=
  h.aligns hl (.refl hl.nonneg)

theorem aligns_right (h : G.Copies ℓ L M ε) (hm : M.Aligns ℓ M' δ) :
    G.Copies ℓ L M' (ε + δ) :=
  h.aligns (.refl hm.nonneg) hm

theorem defect_left (h : G.Copies ℓ L M ε) : L.defect ℓ ≤ 4 * ε := by
  obtain ⟨_, _, _, _, H, _, _, hd, ha, _⟩ := h
  exact ha.defect_le.trans ((add_le_add ((H.le_defect_grRel G ℓ _).trans hd) le_rfl).trans
    (by linarith))


theorem defect_right (h : G.Copies ℓ L M ε) : M.defect ℓ ≤ 4 * ε := by
  obtain ⟨_, _, _, _, _, _, _, hd, _, ha⟩ := h
  exact ha.defect_le.trans ((add_le_add hd le_rfl).trans (by linarith))

theorem post (h : G.Copies ℓ L M ε) (K : Grading Z W ι) (R : RelA X Z) :
    K.Copies ℓ (L.post R) (M.post (G.grRel K R)) (ε + (G.grRel K R).defect ℓ) := by
  obtain ⟨_, _, _, _, H, P, hb, hd, ha, ha'⟩ := h
  refine ⟨_, _, _, _, H, P ≫ᵣ R, hb,
    (H.defect_seq G K ..).trans (add_le_add hd le_rfl),
    (ha.post R).mono (le_add_of_nonneg_right (RelA.defect_nonneg ..)),
    (ha'.post _).trans (Layout.Aligns.of_dist ?_)⟩
  rw [RelA.dist₁_comm]
  exact H.dist₁_seq_right G K ..

end Copies

theorem Blockwise.copies {S : Split X κ} {T : Split Y κ} (h : G.Blockwise S T) :
    G.Copies ℓ S.layout T.layout 0 := by
  refine ⟨_, _, _, _, G, .refl X, h, by simp, Layout.aligns_refl .., ?_⟩
  rw [grRel_refl]
  exact Layout.aligns_refl ..

end rules


open Finset

theorem exists_piece {A B : Sb X} (h : B ≤ A) :
    ∃ Y, ∃ R : RelA X Y, R.dom = A ∧ R.ker = B ∧ R.range = ⊤ ∧ R.mulVal = ⊥ := by
  refine ⟨_, A.incl.asRel.flip ≫ᵣ (A.incl.pull B).proj.asRel, ?_, ?_, ?_, ?_⟩
  · simp [RelA.dom_seq]
  · simp [RelA.ker_seq, RelA.pull, Mor.push_pull, inf_of_le_left h]
  · simp [RelA.range_seq, (A.incl.pull B).proj_epic.range]
  · simp [RelA.mulVal_seq, A.incl_monic.ker]

/-- Every finite exhaustive filtration has a grading. -/
theorem exists_dom {F : ι → Sb X} (hm : Monotone F) (ht : univ.sup F = ⊤) :
    ∃ Y, ∃ G : Grading X Y ι, ∀ i, (G.cut i).dom = F i := by
  have h (i) : (univ.filter (· < i)).sup F ≤ F i :=
    Finset.sup_le fun _ hj => hm (mem_filter.mp hj).2.le
  choose Y R hd hk hr hv using fun i => exists_piece (h i)
  let c := fun i => R i ≫ᵣ (bipro.incl Y i).asRel
  have d (i) : (c i).dom = F i := by simp [c, RelA.dom_seq, hd]
  refine ⟨_, ⟨bipro.split Y, c, ?_, ?_, ?_, by simpa only [d]⟩, d⟩
  · simp [c, RelA.range_seq, hr]
  · simp [c, RelA.mulVal_seq, hv]
  · intro i
    simp only [d]
    simp [c, RelA.ker_seq, (bipro.incl_monic Y i).ker, hk]


theorem exists_sub {F : ι → Sb X} {S : Split X κ} (hm : Monotone F)
    (hs : ∀ i, S.Stable (F i)) :
    ∃ U V, ∃ (T : Split U κ) (W : Split V κ) (H : Grading U V ι) (f : Mor U X),
      f.Monic ∧ f.Blockwise T S ∧ H.Blockwise T W ∧
      ∀ i, f.push (H.cut i).dom = F i := by
  let P := univ.sup F
  have hp : S.Stable P := .finset_sup fun i _ => hs i
  let A := fun i => P.incl.pull (F i)
  have he (i) : P.incl.push (A i) = F i := by
    rw [Mor.push_pull, P.range_incl]
    exact inf_eq_left.mpr (le_sup (mem_univ i))
  have ht : univ.sup A = ⊤ := by
    apply top_unique
    rw [← P.incl_monic.push_le_push, Mor.push_top, P.range_incl]
    exact Finset.sup_le fun i hi => (he i).ge.trans (P.incl.push_mono (le_sup hi))
  obtain ⟨V, H, hd⟩ := exists_dom (P.incl.pull_mono.comp hm) ht
  have stb (i) : hp.sub.Stable (H.cut i).dom := by
    rw [hd]
    simpa using hp.incl.asRel.stable_pull (hs i)
  obtain ⟨_, hw⟩ := exists_blockwise stb
  exact ⟨_, _, _, _, H, _, P.incl_monic, hp.incl, hw, fun i => by rw [hd]; exact he i⟩


/-- If every filtration stage on the left is transported (existentially)
into its counterpart then no extra multiple values arise. -/
theorem mulVal_grRel {G : Grading X Y ι} {H : Grading Z W ι} {R : RelA X Z}
    (h : ∀ i, (G.cut i).dom ≤ R.pull (H.cut i).dom) :
    (G.grRel H R).mulVal = H.grSub R.mulVal := by
  refine le_antisymm ?_ (G.le_mulVal_grRel ..)
  intro y hy
  refine H.mem_grSub.mpr fun i => ?_
  obtain ⟨x, z, hr, hg, hh⟩ := (G.grRel_rel ..).mp hy i
  rw [Mor.map_zero] at hg
  have hk : (G.cut i).ker ≤ R.pull (H.cut i).ker := by
    rw [G.ker]
    exact Finset.sup_le fun j hj => (h j).trans
      (R.flip.push_mono (H.dom_le_ker (mem_filter.mp hj).2))
  obtain ⟨u, hu, hru⟩ := hk hg
  exact ⟨z - u, R.sub_mem_mulVal hr hru, by simpa using (H.cut i).sub hh hu⟩


variable [Finite κ] (G : Grading X Y ι) {ℓ : Length C ℝ} {L : Layout X κ} {δ ε : ℝ}

/-- Extend a layout through a grading if the graded block images still span.
Cost only depends on span deficit and original defect. -/
theorem exists_copies (hs : ℓ.Spans (fun k => G.grSub (L.image k)) δ)
    (hε : L.defect ℓ + 2 * δ ≤ ε) :
    ∃ M, G.Copies ℓ L M ε ∧ M.defect ℓ ≤ ε ∧ ∀ k, G.grSub (L.image k) ≤ M.image k := by
  -- Pull back the filtration, blockwise.
  let F := fun i => L.split.mix fun _ => L.pack.pull (G.cut i).dom
  have hm : Monotone F := fun _ _ h =>
    L.split.mix_mono fun _ => L.pack.flip.push_mono (G.dom_mono h)
  obtain ⟨U, V, S, T, H, f, hf, hb, hH, hd⟩ :=
    exists_sub hm fun _ => L.split.stable_mix _
  let R := f.asRel ≫ᵣ L.pack
  let R' := H.grRel G R
  let M : Layout Y κ := ⟨_, T, R'⟩

  have hv : R'.mulVal = G.grSub L.pack.mulVal := by
    have he : R.mulVal = L.pack.mulVal := by simp [R, RelA.mulVal_seq]
    rw [← he]
    refine mulVal_grRel fun i => ?_
    unfold R
    rw [RelA.seq_pull, RelA.asRel_pull, ← Mor.push_le_iff, hd]
    exact L.split.mix_const_le _

  have hi (k) : G.grSub (L.image k) ≤ M.image k := by
    rw [grSub_le]
    rintro i y ⟨x, ⟨a, ha, hr⟩, hc⟩
    have hm : a ∈ F i := L.split.le_mix _ k ⟨⟨_, ⟨_, hc⟩, hr⟩, ha⟩
    rw [← hd] at hm
    obtain ⟨u, ⟨v, huv⟩, rfl⟩ := hm
    have hus : u ∈ S.block k := by
      rw [Split.block, ← hb.part_monic hf]
      exact ha
    have hvt : v ∈ T.block k := by
      rw [← hH.block]
      exact H.le_grSub _ i ⟨u, hus, huv⟩
    exact ⟨_, hvt, H.le_grRel G R ⟨_, rfl, hr⟩ huv hc⟩

  -- The rank after grading pays for both grading defect and
  -- codimension of the initial alignment witness f.
  have hrank : L.pack.rank ℓ ≤ R'.rank ℓ + δ := by
    have hspan := hs R'.range fun k => (hi k).trans (M.image_le_range k)
    rw [RelA.rank, RelA.rank, hv, len_grSub]
    linarith only [hspan, G.len_eq ℓ, ℓ.sb_le L.pack.range]
  have hc : R'.defect ℓ + f.asRel.defect ℓ ≤ ε := by
    refine le_trans ?_ hε
    rw [RelA.defect_monic _ hf, RelA.defect, Layout.defect, RelA.defect,
      G.len_eq, H.len_eq]
    linarith only [hrank]

  have hd' : R'.defect ℓ ≤ ε :=
    (le_add_of_nonneg_right (RelA.defect_nonneg ..)).trans hc
  refine ⟨M, ⟨_, _, _, _, H, R, hH, hd', ?_,
    .refl ((R'.defect_nonneg ℓ).trans hd')⟩, hd', hi⟩
  refine Layout.Aligns.symm (.of_rel f.asRel hb.asRel ?_)
  change _ + R.dist₁ ℓ R ≤ _
  rw [RelA.dist₁_self, add_zero]
  exact (le_add_of_nonneg_left (RelA.defect_nonneg ..)).trans hc


variable {G}

/-- Image criterion for copying a layout. -/
theorem Copies.of_image {M : Layout Y κ}
    (hs : ℓ.Spans (fun k => G.grSub (L.image k) ⊓ M.image k) δ)
    (hε : 5 * L.defect ℓ + 4 * M.defect ℓ + 12 * δ ≤ ε) :
    G.Copies ℓ L M ε := by
  obtain ⟨M', hc, hd, hi⟩ := G.exists_copies (hs.of_le fun _ => inf_le_left) le_rfl
  have ha := Layout.Aligns.of_image (hs.of_le fun k => inf_le_inf_right _ (hi k)) le_rfl
  exact (hc.aligns_right ha).mono (by linarith)

end Grading
end OAI.NumberTheory.Langlands
