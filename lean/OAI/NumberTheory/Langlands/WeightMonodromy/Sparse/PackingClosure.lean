module

public import OAI.NumberTheory.Langlands.WeightMonodromy.PackLaw
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed.Saw
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Deficit
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic
import OAI.NumberTheory.Langlands.PhaseFold
import OAI.NumberTheory.Langlands.PhaseData.ContactLE
import OAI.NumberTheory.Langlands.Layout.Align
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.WinBasic

/-!
# Proof of sheet packing

The wild law and length bookkeeping give all the exact piece statements.
The local stack deficit estimate is used at the end to estimate
the defect of refining down to slots.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse

open Restr PlaceDiagram Incidence Finset
open scoped Ac

variable {C : Ac.{0}} [Abel C]
variable {ι : Type} [Fintype ι]

private theorem range_desc {X : ι → C} {Y : C} (F : ∀ i, Mor (X i) Y) :
    (bipro.desc F).range = univ.sup fun i => (F i).range := by
  apply le_antisymm
  · rw [← Mor.push_top, Mor.push_le_iff, ← (bipro.split X).sup_block]
    refine Finset.sup_le (fun i _ => Mor.push_le_iff.mp ?_)
    rw [bipro.split_block, ← Mor.range_seq, bipro.incl_desc]
    exact le_sup (f := fun i => (F i).range) (mem_univ i)
  · refine Finset.sup_le fun i _ => ?_
    rw [← bipro.incl_desc F i]
    exact Mor.range_seq_le ..

private theorem mix_eq {X : C} (S : Split X ι) (A : ι → Sb X) (h : ∀ i, A i ≤ S.block i) :
    S.mix A = univ.sup A := by
  apply le_antisymm
  · exact (S.mix_le_iff A).mpr (fun i => inf_le_left.trans (le_sup (mem_univ _)))
  · refine Finset.sup_le (fun i _ => ?_)
    exact (le_inf le_rfl (h i)).trans (S.le_mix A i)

variable [Measured C]

private theorem gap {X : C} (A B : ι → Sb X) (h : A ≤ B) :
    ∑ i, (len C).sb (A i) - (len C).sb (univ.sup A) ≤
      ∑ i, (len C).sb (B i) - (len C).sb (univ.sup B) := by
  have hd (u : Finset ι) : (len C).sbDist (u.sup A) (u.sup B) ≤
      ∑ i ∈ u, ((len C).sb (B i) - (len C).sb (A i)) := by
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      rw [sup_insert, sup_insert, sum_insert hi, ← (len C).sbDist_of_le (h i)]
      exact ((len C).sbDist_sup ..).trans (add_le_add le_rfl ih)
  specialize hd univ
  rw [sum_sub_distrib, (len C).sbDist_of_le (sup_mono_fun (fun i _ => h i))] at hd
  linarith

variable {V A G : Type} [Fintype A] [Finite G]
variable {W : World V A G} {v : V} {p : PlaceDiagram C A G} {n : ℝ}
variable {P : PhaseData G} {z : Station A} {l t : ℝ}
variable {Q : Meshed G ι} {f k : ℕ}

private structure Case [Finite G] [Fintype ι] (W : World V A G) (v : V) (p : PlaceDiagram C A G) (n : ℝ)
    (P : PhaseData G) (z : Station A) (l t : ℝ) (Q : Meshed G ι) (f k : ℕ) : Prop where
  base : SheetBase W v p n P
  ok : z.Ok W v
  lt : l ≤ t
  sheet : Q.Sheet P f k

namespace Case

variable (h : Case W v p n P z l t Q f k)
include h

local notation "u" => Q.highOrd z.H
local notation "ℓ" => len C

private theorem ord : 0 ≤ u := h.sheet.highOrd_nonneg h.ok.H_nonneg

private theorem width' : 0 ≤ width z.x := h.ok.width.symm ▸ h.ok.H_nonneg

private theorem short (i : Q.Piece P) : W.Short (Q.pieceBand P i) :=
  h.sheet.short_pieceBand h.base.span i

private theorem slab : ℓ (p.slab z.x l t) = n * (t - l) * z.H := by
  rw [(h.base.basic.slab h.width').len h.lt, h.ok.width]
  ring

set_option backward.isDefEq.respectTransparency.types false in
private theorem sum_mass (s : ℝ) : ∑ i, mass (s*u) (Q.pieceBand P i) = s * z.H := by
  have hm := h.sheet.sum_mass_pieceBand z.H
  simpa [mass, mul_assoc, ← mul_sum] using congrArg (s * ·) hm

private theorem age_len {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (ℓ).sb (p.age z Q P l t s) = n * (t - l) * (s * z.H) := by
  have hw := mul_nonneg hs.1 h.ord
  have ha := h.base.wild.sheet h.width' h.ok.hub (fun _ => s*u) _ (fun _ => hw) h.short
    (h.sheet.apart h.base.phase _) (h.sheet.uniform h.base.phase hw) h.lt
  rw [h.ok.width, h.sum_mass, min_eq_right (mul_le_of_le_one_left h.ok.H_nonneg hs.2)] at ha
  exact ha

private theorem iso : (p.piecePack z Q P l t).IsIso := by
  have hr : (ℓ).rk (p.piecePack z Q P l t) = n * (t - l) * z.H := by
    rw [piecePack, Length.rk, range_desc]
    have ha := h.age_len ⟨zero_le_one, le_rfl⟩
    unfold age pieceAge at ha
    rw [one_mul, one_mul] at ha
    exact ha
  rw [(len_faithful C).isIso_iff, hr, h.slab, and_iff_left rfl, (ℓ).apply_bipro]
  have hj (i : Q.Piece P) := (h.base.basic.jet z.hub h.ord (h.short i)).len h.lt
  simp only [pieceJet, hj, ← mul_sum, h.sheet.sum_mass_pieceBand]
  ring

private theorem piece_mono (i : Q.Piece P) : ((p.pieceEmit z Q P i).seg l t).Monic := by
  have := (bipro.incl_monic _ i).seq h.iso.monic
  rwa [piecePack, bipro.incl_desc] at this

private theorem exists_split : ∃ S, p.PieceSplit z Q P l t S := by
  refine ⟨(bipro.split _).push h.iso.epic (by simp [h.iso.monic.ker]), fun i => ?_⟩
  rw [Split.block, Split.part_push, ← Split.block, bipro.split_block, ← Mor.range_seq,
    piecePack, bipro.incl_desc]
  rfl

local notation "E" w:max J:max => Mor.seg (p.emit z.hub w J z.x) l t
local notation "J" => Q.slotBand

private theorem send {a b : ℝ} {I K : Band G} (ha : 0 ≤ a) (hab : a ≤ b)
    (hle : I ≤ K) (hs : W.Short K) :
    ((p.send z.hub a I z.hub b K).seg l t ≫ₐ E b K) = E a I := by
  rw [← Mor.seg_seq, h.base.basic.send_emit h.width' le_rfl h.ok.hub.ge ha hab hle hs]

private theorem inc {a b : ℝ} {I K : Band G} (ha : 0 ≤ a) (hab : a ≤ b)
    (hle : I ≤ K) (hs : W.Short K) : (E a I).range ≤ (E b K).range := by
  rw [← h.send ha hab hle hs]
  exact Mor.range_seq_le ..

private theorem age_mono : MonotoneOn (p.age z Q P l t) (Set.Icc 0 1) :=
  fun _ hs _ _ he => sup_mono_fun (fun i _ =>
    h.inc (mul_nonneg hs.1 h.ord) (mul_le_mul_of_nonneg_right he h.ord) le_rfl (h.short i))

private theorem age_block {S} (hS : p.PieceSplit z Q P l t S) {s}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (i) :
    p.pieceAge z Q P l t s i ≤ S.block i := by
  rw [hS]
  exact h.inc (mul_nonneg hs.1 h.ord) (mul_le_of_le_one_left h.ord hs.2) le_rfl (h.short i)

private theorem age_mix {S} (hS : p.PieceSplit z Q P l t S) {s}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    p.age z Q P l t s = S.mix (p.pieceAge z Q P l t s) :=
  (mix_eq _ _ (h.age_block hS hs)).symm

private theorem slot_short (i : Q.Vert) : W.Short (J i) :=
  h.sheet.short_slotBand h.base.span i

private theorem slot_mono {w : ℝ} (hw : 0 ≤ w) (hle : w ≤ u) (i : Q.Vert) :
    (E w (J i)).Monic := by
  rw [← h.send hw hle (Q.slotBand_le P i) (h.short _)]
  exact (h.base.basic.send_mono _ hw hle (Q.slotBand_le P i) (h.short _) _ _).seq (h.piece_mono _)

private theorem slot_le {w : ℝ} (hw : 0 ≤ w) (i : Q.Vert) :
    (E w (J i)).range ≤ (E w (Q.pieceBand P (Q.pieceOf P i))).range :=
  h.inc hw le_rfl (Q.slotBand_le P i) (h.short _)

private theorem slot_len (i : Q.Vert) :
    ℓ (p.slotJet z Q i l t) = n * (t - l) * Q.highMass z.H i := by
  rw [slotJet, (h.base.basic.jet _ h.ord (h.slot_short i)).len h.lt, h.sheet.mass_slotBand]
  ring

local notation "L" => p.slotLayout z Q l t

private theorem slot_total : ℓ (L).obj = n * (t - l) * z.H := by
  change ℓ (bipro _) = _
  rw [(ℓ).apply_bipro]
  simp only [h.slot_len, ← mul_sum, h.sheet.good.sum_highMass]

private theorem slot_sum {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i, (ℓ).sb (E (s*u) (J i)).range) = n * (t-l) * (s*z.H) := by
  have hw := mul_nonneg hs.1 h.ord
  have hj (i : Q.Vert) := ((ℓ).rk_monic (h.slot_mono hw (mul_le_of_le_one_left h.ord hs.2) i)).trans
    ((h.base.basic.jet _ hw (h.slot_short i)).len h.lt)
  unfold Length.rk at hj
  have he : s*u = Q.highOrd (s*z.H) := (mul_div_assoc ..).symm
  simp only [hj, ← mul_sum]
  rw [he, h.sheet.sum_mass_slotBand]
  ring

private theorem defect_eq :
    (L).defect ℓ = 2 * (n * (t - l) * z.H - (ℓ).sb (univ.sup fun i => (E u (J i)).range)) := by
  rw [Layout.defect, RelA.defect, h.slot_total, h.slab]
  change _ + _ - 2 * (p.slotPack z Q l t).asRel.rank ℓ = _
  rw [RelA.rank_asRel, Length.rk, slotPack, range_desc, ← two_mul, ← mul_sub]

private theorem slot_age {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let B := univ.sup fun i => (E (s*u) (J i)).range
    B ≤ p.age z Q P l t s ∧ (ℓ).sb (p.age z Q P l t s) ≤ (ℓ).sb B + (L).defect ℓ := by
  have hw := mul_nonneg hs.1 h.ord
  dsimp only
  constructor
  · exact Finset.sup_le fun i _ => (h.slot_le hw i).trans (le_sup (f := p.pieceAge z Q P l t s)
      (mem_univ (Q.pieceOf P i)))
  · have hg := gap (fun i => (E (s*u) (J i)).range) (fun i => (E u (J i)).range)
      (fun i => h.inc hw (mul_le_of_le_one_left h.ord hs.2) le_rfl (h.slot_short i))
    have he := h.slot_sum ⟨zero_le_one, le_rfl⟩
    rw [one_mul, one_mul] at he
    rw [h.slot_sum hs, he] at hg
    rw [h.age_len hs]
    linarith [(L).defect_nonneg ℓ, h.defect_eq]

private theorem slot_refines {S} (hS : p.PieceSplit z Q P l t S) :
    (L).Refines ℓ S.layout (Q.pieceOf P) (2 * (L).defect ℓ) := by
  have hb : (p.slotPack z Q l t).Blockwise ((bipro.split _).map (Q.pieceOf P)) S := by
    refine Mor.blockwise_iff_block.mpr (fun i => ?_)
    rw [Split.block_map]
    refine (bipro.split _).part_le _ (B := (p.slotPack z Q l t).pull (S.block i)) ?_
    intro j hj
    change Q.pieceOf P j = i at hj
    subst i
    rw [bipro.split_block, ← Mor.push_le_iff, ← Mor.range_seq, slotPack, bipro.incl_desc, hS]
    exact h.slot_le h.ord j
  refine Layout.Aligns.of_rel (L).pack hb.asRel ?_
  simp
  exact le_mul_of_one_le_left ((L).defect_nonneg ℓ) (by norm_num)

private theorem loss {b} (hb : P.ContactLE Q.S b) {Y : Sb (p.slab z.x l t)}
    (hY : ∀ j, (E u (J j)).range ≤ Y) (i : Q.Piece P) :
    n * (t - l) * mass u (Q.pieceBand P i) - (ℓ).sb (Y ⊓ p.piece z Q P l t i) ≤
      n * mass u (Q.pieceBand P i) * u * b * Real.exp Q.I.hi := by
  let X := Q.stack P i
  have hc : P.ContactLE X.labels b := hb.subset h.base.phase (P.fiber_subset _ _)
  have hb0 := hb.nonneg h.base.phase h.sheet.labels
  rw [piece, ← Mor.push_pull, (ℓ).sb_push_monic (h.piece_mono i)]
  have hd := h.base.wild.deficit h.base.basic h.base.phase h.base.ultra h.base.weight.le h.ord
    (h.sheet.valid_stack h.base.span i) h.lt hc (((p.pieceEmit z Q P i).seg l t).pull Y)
  apply le_trans (b := n * mass u X.band * u * b * Real.exp X.r)
  · refine hd (fun g hg => Mor.push_le_iff.mp ?_)
    let a : ↥X.labels := ⟨g,hg⟩
    let j := Q.slot P i a
    have he : (⟨X.l, X.r, {g}⟩ : Stack G).band = J j := by
      rw [Stack.band]
      dsimp only
      rw [Finset.coe_singleton]
      rfl
    have hl : J j ≤ X.band := by
      change _ ≤ Q.pieceBand P i
      simpa only [j, Q.pieceOf_slot] using Q.slotBand_le P j
    erw [PlaceDiagram.group, he, ← Mor.range_seq]
    exact (congrArg Mor.range (h.send h.ord le_rfl hl (h.short i))).le.trans (hY j)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h.sheet.partition.le i.1).2)
      (mul_nonneg (mul_nonneg (mul_nonneg h.base.weight.le ?_) h.ord) hb0)
    exact mul_nonneg h.ord (div_nonneg (Band.mass_nonneg _) (Nat.cast_nonneg _))

private theorem slot_defect {b} (hb : P.ContactLE Q.S b) :
    (L).defect ℓ ≤ 100 * n * z.H * u * b * Real.exp Q.I.hi := by
  rw [h.defect_eq]
  let Y := univ.sup fun j => (E u (J j)).range
  have hY (j) : (E u (J j)).range ≤ Y := le_sup (f := fun j => (E u (J j)).range) (mem_univ j)
  obtain ⟨S, hS⟩ := h.exists_split
  have hd := sum_le_sum (s := univ) (fun i _ => h.loss hb hY i)
  unfold PieceSplit at hS
  simp only [sum_sub_distrib, ← hS, ← sum_mul, ← mul_sum, h.sheet.sum_mass_pieceBand] at hd
  have hl := (ℓ).sb_mono (S.mix_const_le Y)
  rw [S.len_mix] at hl
  have hb0 := hb.nonneg h.base.phase h.sheet.labels
  have : 0 ≤ n * z.H * u * b * Real.exp Q.I.hi := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg h.base.weight.le h.ok.H_nonneg) h.ord) hb0)
    (Real.exp_pos _).le
  change 2 * (_ - (ℓ).sb Y) ≤ _
  linarith

private theorem packs : p.Packs n z Q P l t where
  piecePack_iso := h.iso
  piece_mono := h.piece_mono
  exists_pieceSplit := h.exists_split
  age_len := h.age_len
  age_mono := h.age_mono
  age_inf hs i := by
    obtain ⟨S, hS⟩ := h.exists_split
    rw [h.age_mix hS hs, ← hS, S.mix_inf_block, inf_eq_left.mpr (h.age_block hS hs i)]
  age_stable hs S hS := by rw [h.age_mix hS hs]; exact S.stable_mix _
  slot_mono := h.slot_mono h.ord le_rfl
  slot_len := h.slot_len
  slot_total := h.slot_total
  slot_defect := h.slot_defect
  slot_age := h.slot_age
  slot_le := h.slot_le h.ord
  slot_refines := h.slot_refines

set_option backward.isDefEq.respectTransparency.types false in
private theorem compl {κ : Type} [Fintype κ] {Q' : Meshed G κ} {f' k'}
    (h' : Case W v p n P z l t Q' f' k') (hd : Disjoint (P.support Q.S) (P.support Q'.S))
    {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsCompl (p.age z Q P l t s) (p.age z Q' P l t (1-s)) := by
  let X := p.age z Q P l t s
  let Y := p.age z Q' P l t (1-s)
  have hs' : 1-s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  suffices he : X ⊔ Y = ⊤ by
    refine ⟨disjoint_iff.mpr ((len_faithful C).sb_eq_zero.mp ?_), codisjoint_iff.mpr he⟩
    have hm := (ℓ).modular X Y
    rw [he, (ℓ).sb_top, h.slab, h.age_len hs, h'.age_len hs'] at hm
    change (ℓ).sb (X ⊓ Y) = _
    linarith
  have hu := mul_nonneg hs.1 h.ord
  have hu' := mul_nonneg hs'.1 h'.ord
  let K := Sum.elim (Q.pieceBand P) (Q'.pieceBand P)
  let w : Q.Piece P ⊕ Q'.Piece P → ℝ := Sum.elim (fun _ => s*u)
    (fun _ => (1-s) * Q'.highOrd z.H)
  have hw : 0 ≤ w := by rintro (i|i); exact hu; exact hu'
  have hk (i) : W.Short (K i) := by cases i; exact h.short _; exact h'.short _
  let F i := (K i).profile (w i)
  have hcross (i j) : P.Apart (F (.inl i)) (F (.inr j)) := by
    intro x r
    by_cases hr : r ∈ P.support Q.S
    · exact Or.inr (h'.sheet.fold_zero _ x (Set.disjoint_left.mp hd hr) j)
    · exact Or.inl (h.sheet.fold_zero _ x hr i)
  have ha : Pairwise fun i j => P.Apart (F i) (F j) := by
    rintro (i|i) (j|j) hij
    · exact h.sheet.apart h.base.phase _ (ne_of_apply_ne _ hij)
    · exact hcross i j
    · exact fun _ _ => (hcross j i _ _).symm
    · exact h'.sheet.apart h.base.phase _ (ne_of_apply_ne _ hij)
  have hf : P.Uniform (∑ i, F i) := by
    intro x y r
    rw [Fintype.sum_sum_type, P.fold_add h.base.phase.L_pos, P.fold_add h.base.phase.L_pos]
    exact congrArg₂ _ (h.sheet.uniform h.base.phase hu x y r)
      (h'.sheet.uniform h.base.phase hu' x y r)
  have hm : ∑ i, mass (w i) (K i) = z.H := by
    simp only [Fintype.sum_sum_type, w, K, Sum.elim_inl, Sum.elim_inr, h.sum_mass, h'.sum_mass]
    ring
  have hj := h.base.wild.sheet h.width' h.ok.hub w K hw hk ha hf h.lt
  rw [h.ok.width, hm, min_self, ← h.slab, ← (ℓ).sb_top] at hj
  rw [eq_top_iff, ← (len_faithful C).sb_eq le_top hj]
  refine Finset.sup_le ?_
  rintro (i|i) -
  · exact (le_sup (f := p.pieceAge z Q P l t s) (mem_univ i)).trans le_sup_left
  · exact (le_sup (f := p.pieceAge z Q' P l t (1-s)) (mem_univ i)).trans le_sup_right

end Case

public theorem packingAPI : PackingAPI where
  packsAll hb _ hz :=
    { packs := fun h _ _ hlt => Case.packs ⟨hb, hz, hlt, h⟩
      age_isCompl := fun h _ _ _ h' hd _ _ hlt _ hs =>
        Case.compl ⟨hb, hz, hlt, h⟩ ⟨hb, hz, hlt, h'⟩ hd hs }

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse
