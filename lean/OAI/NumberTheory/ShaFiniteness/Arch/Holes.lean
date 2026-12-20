module

public import OAI.NumberTheory.ShaFiniteness.Arch.Paint
import OAI.NumberTheory.ShaFiniteness.FS.RankOp
import OAI.NumberTheory.RankCircuits.Glaze.Column
import Mathlib.Logic.Equiv.Fintype

/-!
# Through low-rank masks

Use the Glaze factorization to convert controlled rank data
to a small spectator mask (shared across places).
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits NSA Growth NumberField

namespace OAI.NumberTheory.ShaFiniteness.Arch.Paint

variable {S : Obj.{0}} [HIdx S]

open Classical in
@[internal] def veil (p : IPred S) : HMatrix S S ℂ :=
  ★ᵢ[S](Matrix.diagonal (fun i => if p i then 1 else 0))

@[internal] def rk (m : HMatrix S S ℂ) : ℕˢ := ★ᵢ[S](m.rank)

private lemma factor_single {m : HMatrix S S ℂ} (p : IPred S)
    (hr : rk m ≤ ★(Nat.card {i // p i}))
    {x : ℝˢ} (hp : 0 ≤ x) (hd : (hcard S : ℝˢ) ≤ hexp x) (h : Lip m x) :
    ∃ a b, Lip a (x+x+x) ∧ Lip b (x+x+x) ∧ m = a * veil p * b := by
  standardize with hr hp hd h
  classical
  obtain ⟨a,b,t,ha,hb,hz,ht,rfl⟩ := Glaze.compress hp hd m h
  obtain ⟨s,hs,he⟩ := Finset.le_card_iff_exists_subset_card.mp
    (show t.card ≤ (Finset.univ.filter p).card from by
      simpa [ht, Nat.card_eq_fintype_card, Fintype.card_subtype] using hr)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq t s he.symm

  refine ⟨a.submatrix id e.symm, b.submatrix e.symm id, fun i j => ha.entry ..,
    fun i j => hb.entry .., ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv e
  intro k
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  by_cases hk : k ∈ t
  · have : p (e k) := (Finset.mem_filter.mp
      (hs (by rw [← he]; exact Finset.mem_map.mpr ⟨k,hk,rfl⟩))).2
    simp [this]
  · simp [hz k j hk]

variable {D : Script}

lemma veil_eq (p : IPred D.S) (v : InfinitePlace D.K) :
    veil p = wet D (Op.mask p) v := by
  unfold wet
  standardize
  ext i j
  simp [Matrix.diagonal_apply]
  split_ifs <;> simp [MonoidAlgebra.one_def]

def Thin (M : Paint D) (ε : ℝ) : Prop :=
  ∀ v, (rk (M v) : ℝˢ) ≤ std ε * hcard D.S


private lemma mask_of (m : HMatrix S S ℂ) : ∃ p : IPred S, ★(Nat.card {i // p i}) = rk m := by
  standardize
  obtain ⟨s,-,h⟩ := Finset.le_card_iff_exists_subset_card.mp
    (m.rank_le_card_width.trans_eq Finset.card_univ.symm)
  exact ⟨(· ∈ s), by simpa using h⟩

lemma factor {M : Paint D} {ε : ℝ} (h : Rate M 0) (t : Thin M ε) :
    ∃ (p : IPred D.S) (A B : Paint D), (Op.mask p : D.R).rank ≤ ε ∧
      Rate A 0 ∧ Rate B 0 ∧ M = A * wet D (Op.mask p) * B := by
  obtain ⟨v,hv⟩ := Finite.exists_max fun v => rk (M v)
  obtain ⟨p,hp⟩ := mask_of (M v)
  obtain ⟨x,hx,e⟩ := h.uniform
  have hcard1 : 1 ≤ (hcard D.S : ℝˢ) := by
    have hs := D.ne
    have _f : HFinite D.S := inferInstance
    standardize with hs _f
    exact_mod_cast Nat.card_pos
  have hc : 0 < (hcard D.S : ℝˢ) := zero_lt_one.trans_le hcard1
  let y := max x (hlog (hcard D.S))
  have yp : 0 ≤ y :=
    le_trans (by standardize with hcard1; exact Real.log_nonneg hcard1) (le_max_right ..)
  have yd : (hcard D.S : ℝˢ) ≤ hexp y := by
    unfold y
    standardize with hc
    exact (Real.log_le_iff_le_exp hc).mp (le_max_right ..)

  have ey : HasSt (y / D.n) 0 := by
    unfold y
    rw [← max_div_div_right (Op.cast_nonneg _)]
    simpa using e.max (Op.st_div_of_small (Fits.large D.S) Fits.small)
  have e3 : HasSt ((y+y+y) / D.n) 0 := by
    rw [add_div, add_div]; simpa using (ey.add ey).add ey
  choose A B ha hb E using fun w =>
    factor_single p ((hv w).trans_eq hp.symm) yp yd ((hx w).mono (le_max_left ..))
  refine ⟨p,A,B,?_,fun w => ⟨_,ha w,e3⟩,fun w => ⟨_,hb w,e3⟩, ?_⟩
  · apply (Op.rank_hasSt _ |>.le (HasSt.of_std _)).mpr
    apply AlmostLE.of_le
    rw [Op.rawRank_mask, hp]
    exact (div_le_iff₀ hc).mpr (t v)
  · funext w
    rw [Pi.mul_apply, Pi.mul_apply, ← veil_eq]
    exact E w

end OAI.NumberTheory.ShaFiniteness.Arch.Paint
