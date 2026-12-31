module

public import OAI.NumberTheory.Langlands.BZ.Classification
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZ.SegmentBasic

/-!
# Endpoints of segments

Combinatorics of the detection deduction (P6 pu:deduction). If the
representation is unitarizable and the strict bound holds, and the
real poles from pairing against unitary supercuspidals are nonpositive
half-integers (here encoded by a condition on segment endpoints), the
representation is tempered.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint

open BZ
open scoped Classical

variable {K : Type} [NontriviallyNormedField K]

/-- Real half-integral point indexed by a spin. -/
def tip (h : ℕ) : ℝ := -(h : ℝ)/2

/-- Centered segment. -/
def centered (σ : UPCusp K) (h : ℕ) : Seg K := ⟨σ.toLetter, h⟩

/-- Position of the real pole detected by pairing with the dual of
the segment's base. -/
def endpoint (a : Seg K) : ℝ := tip a.ht - a.exp

def key (a : Seg K) : UPCusp K × ℝ := (a.base, endpoint a)

lemma eq_of_endpoint {a : Seg K} {h : ℕ} (hb : |a.exp| < 1/2) (he : tip h = endpoint a) :
    a.ht = h ∧ a.exp = 0 := by
  unfold endpoint tip at he
  have hh : a.ht = h := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hb
    have h₁ : a.ht < h + 1 := by
      exact_mod_cast (by linarith : (a.ht : ℝ) < h + 1)
    have h₂ : h < a.ht + 1 := by
      exact_mod_cast (by linarith : (h : ℝ) < a.ht + 1)
    omega
  subst h
  exact ⟨rfl, by linarith⟩

lemma centered_base (σ : UPCusp K) (h : ℕ) : (centered σ h).base = σ := rfl

lemma centered_ht (σ : UPCusp K) (h : ℕ) : (centered σ h).ht = h := rfl

lemma centered_exp (σ : UPCusp K) (h : ℕ) : (centered σ h).exp = 0 := rfl

lemma centered_of_exp {a : Seg K} (he : a.exp = 0) : centered a.base a.ht = a :=
  Seg.ext (Letter.ext rfl he.symm) rfl

lemma base_rank_le_seg (a : Seg K) : a.base.rank ≤ a.rank :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

variable [LocalFld K] [IsUltrametricDist K]
  {x : Irr K} {a : Seg K}

/-- Multiplicity of a pole in a probe. -/
def edge (x : Irr K) (σ : UPCusp K) (t : ℝ) : ℕ :=
  (x.blocks.map key).count (σ, t)

/-- The strict bound of pu:strict. -/
def Strict (x : Irr K) : Prop := ∀ a ∈ x.blocks, |a.exp| < 1/2

lemma edge_pos (ha : a ∈ x.blocks) : 0 < edge x a.base (endpoint a) :=
  Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨_, ha, rfl⟩)

lemma edge_tip (hs : Strict x) (σ : UPCusp K) (h : ℕ) :
    edge x σ (tip h) = x.blocks.count (centered σ h) := by
  rw [edge, Multiset.count_map, Multiset.count_eq_card_filter_eq]
  congr 1
  apply Multiset.filter_congr
  intro a ha
  constructor
  · intro he
    obtain ⟨rfl, he'⟩ := Prod.mk.inj he
    obtain ⟨rfl, hz⟩ := eq_of_endpoint (hs a ha) he'
    exact centered_of_exp hz
  · rintro rfl
    rw [key, endpoint, centered_base, centered_ht, centered_exp, sub_zero]

variable [Classification K]

lemma blocks_probe (σ : UPCusp K) : σ.toIrr.blocks = {centered σ 0} := by
  have e : σ.toIrr = σ.toLetter.toSeg.st := by
    refine Irr.generic_ext σ.generic (Seg.generic_st _) ?_
    rw [← σ.toIrr_toLetter, Letter.support_toIrr, Seg.support_st, Letter.letters_toSeg]
    rfl
  rw [e, Seg.blocks_st]
  rfl

lemma probe_tempered (σ : UPCusp K) : σ.toIrr.Tempered := by
  intro a ha
  rw [blocks_probe, Multiset.mem_singleton] at ha
  rw [ha, centered_exp]

lemma Strict.dual (hs : Strict x) : Strict x.dual := by
  intro a ha
  rw [Irr.blocks_dual] at ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
  rw [Seg.exp_dual, abs_neg]
  exact hs b hb

lemma tempered_dual (ht : x.Tempered) : x.dual.Tempered := by
  intro a ha
  rw [Irr.blocks_dual] at ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
  rw [Seg.exp_dual, ht b hb, neg_zero]

lemma mirror (hu : x.rep.Unitarizable) (ha : a ∈ x.blocks) : a.hermDual ∈ x.blocks := by
  rw [← x.hermDual_eq hu, Irr.blocks_hermDual]
  exact Multiset.mem_map.mpr ⟨_, ha, rfl⟩

lemma base_rank_le (ha : a ∈ x.blocks) : a.base.rank ≤ x.rank := by
  apply (base_rank_le_seg a).trans
  rw [← x.sum_blocks_rank]
  exact Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨_, ha, rfl⟩)

lemma half_rank (hu : x.rep.Unitarizable) (ha : a ∈ x.blocks) (hz : a.exp ≠ 0) :
    2 * a.rank ≤ x.rank := by
  have h := mirror hu ha
  have hne : a.hermDual ≠ a := fun e ↦ hz (by
    have ee : -a.exp = a.exp := congrArg Seg.exp e
    linarith)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  rw [ht, Multiset.mem_cons] at h
  rw [two_mul, ← x.sum_blocks_rank, ht, Multiset.map_cons, Multiset.sum_cons]
  apply Nat.add_le_add_left
  apply Multiset.le_sum_of_mem
  exact Multiset.mem_map.mpr ⟨a.hermDual, h.resolve_left hne, rfl⟩

/-- Detection only needs probes up to half the rank. -/
theorem tempered_of_half (hu : x.rep.Unitarizable) (hs : Strict x)
    (h : ∀ (σ : UPCusp K), 2 * σ.rank ≤ x.rank →
      ∀ t, 0 < edge x σ t → ∃ k, tip k = t) :
    x.Tempered := by
  intro a ha
  by_contra hz
  have hr : 2 * a.base.rank ≤ x.rank :=
    (Nat.mul_le_mul_left 2 (base_rank_le_seg a)).trans (half_rank hu ha hz)
  obtain ⟨_, he⟩ := h a.base hr _ (edge_pos ha)
  exact hz (eq_of_endpoint (hs a ha) he).2

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint
