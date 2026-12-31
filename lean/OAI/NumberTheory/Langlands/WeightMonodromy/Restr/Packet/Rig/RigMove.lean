module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig
import OAI.NumberTheory.Langlands.WeightMonodromy.Digits
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.AR.Determinant

/-!
# Motion on finite rigs

Geometry of widths. Digit kernels specialize cleanly, including
their mutual disjointness in CRT squares.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig

open scoped Ac
open Filter Thick
open Request

variable {K P : GField} {r : Request K P}

lemma wide_node (D : ℝ) (x : r.A → ℝ) :
    wide D (r.node D x) = max (width x) 0 := by
  let t : Digits →+ ℝ :=
    ⟨⟨Digits.total, Digits.total_zero⟩, Digits.total_add⟩
  rw [wide, node, ← clipped_width]
  have ht (p w) : t (Finsupp.single p w) = w := Digits.total_single ..
  change D - t _ = _
  rw [map_sum]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      share, mul_div_cancel₀ _ (r.share_pos.ne'), sub_sub_cancel]
  rfl

lemma node_fit (x : r.A → ℝ) : ∀ᶠ D in atTop, Fit D (r.node D x) :=
  (node_nonneg x).mono fun D hd =>
    ⟨hd, sub_nonneg.mp ((le_max_right ..).trans (wide_node D x).ge)⟩

lemma wide_spur (v : r.V) (s : ℝ) :
    Tendsto (fun D => wide D (r.spur D v s)) atTop atTop := by
  cases ha : r.world.addr v with
  | none =>
    simp only [spur_none ha, wide, Digits.total_zero, sub_zero]
    exact tendsto_id
  | some a =>
    simp only [spur_some ha, wide, Digits.total_single, sub_sub_eq_add_sub, add_sub_right_comm _ s]
    exact tendsto_atTop_add_const_right _ s (share_rest ha)

lemma spur_fit (v : r.V) (s : ℝ) : ∀ᶠ D in atTop, Fit D (r.spur D v s) := by
  filter_upwards [spur_nonneg v s, (wide_spur v s).eventually (eventually_ge_atTop 0)] with D g h
  exact ⟨g, sub_nonneg.mp h⟩

variable {D : ℝ} {R : AR (weights P)} {S : R.Stationary} (B : Rig r D S)

abbrev map (v : r.V) (ν μ) := (R.win v.val).map (B.proj ν μ)

abbrev atWin (v : r.V) (a b : ℝ) (ν μ) := (B.map v ν μ).seg a b

namespace Law

variable {B} (h : B.Law) (v : r.V) {ν μ τ : Digits}
include h

lemma map_self (g : Fit D ν) : B.map v ν ν = aid _ := by
  rw [← (R.win v.val).map_aid]
  exact R.win_map_congr _ (by rw [R.gen.map_aid]; exact h.self g)

lemma map_trans (g : Fit D ν) (j : Fit D μ) (k : Fit D τ) (p : ν ≤ μ) (q : μ ≤ τ) :
    B.map v ν μ ≫ₐ B.map v μ τ = B.map v ν τ := by
  rw [map, map, ← (R.win v.val).map_seq]
  exact R.win_map_congr _ (by rw [R.gen.map_seq]; exact h.trans g j k p q)

lemma at_epic (a b) (g : Fit D ν) (j : Fit D μ) (p : ν ≤ μ) :
    (B.atWin v a b ν μ).Epic :=
  (h.flat.strict _).epic (h.epic g j p) v.val a b

lemma at_ker (a b) (g : Fit D ν) (j : Fit D μ) (p : ν ≤ μ) :
    (B.atWin v a b ν μ).ker = R.sp v.val (B.digits ν (μ-ν)) a b := by
  rw [← h.ker g j p]
  exact ((h.flat.strict _).sp_ker ..).symm

private lemma rk_ker (g : Fit D ν) (j : Fit D μ) (p : ν ≤ μ) :
    rk (B.gen ν μ).ker = K.d * (μ.total - ν.total) := by
  have t := (len _).ker_add_rk (B.gen ν μ)
  rw [Length.rk, (h.epic g j p).range, Length.sb_top, h.rank g, h.rank j] at t
  rw [Sb.rk_eq, eq_sub_iff_add_eq.mpr t, wide, wide]
  ring

private lemma crt (g : Fit D ν) (j : Fit D μ) (k : Fit D τ)
    (e : ν = μ ⊓ τ) (l : Fit D (μ ⊔ τ)) :
    (B.gen ν μ).ker ⊓ (B.gen ν τ).ker = ⊥ := by
  have p := e.le.trans inf_le_left
  have q := e.le.trans inf_le_right
  have s := p.trans (show μ ≤ μ ⊔ τ from le_sup_left)
  have t := rk_sup_add_rk_inf (B.gen ν μ).ker (B.gen ν τ).ker
  have eq : (B.gen ν μ).ker ⊔ (B.gen ν τ).ker = (B.gen ν (μ ⊔ τ)).ker := by
    rw [h.ker g j p, h.ker g k q, h.ker g l s, sup_sub,
      h.digits_sup g (sub_nonneg.mpr p) (sub_nonneg.mpr q)]
  rw [eq, h.rk_ker g j p, h.rk_ker g k q, h.rk_ker g l s] at t
  have tot : (μ ⊔ τ).total + ν.total = μ.total + τ.total := by
    rw [← Digits.total_add, ← Digits.total_add, e]
    congr 1
    ext
    simp only [Finsupp.add_apply, Finsupp.inf_apply, Finsupp.sup_apply]
    exact max_add_min _ _
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [Sb.rk_bot]
  rw [eq_sub_iff_add_eq.mpr tot] at t
  linarith

lemma at_crt (a b) (g : Fit D ν) (j : Fit D μ) (k : Fit D τ)
    (e : ν = μ ⊓ τ) (l : Fit D (μ ⊔ τ)) :
    (B.atWin v a b ν μ).ker ⊓ (B.atWin v a b ν τ).ker = ⊥ := by
  change ((R.winAt _ _ _).map _).ker ⊓ ((R.winAt _ _ _).map _).ker = ⊥
  rw [← (h.flat.strict _).sp_ker, ← (h.flat.strict _).sp_ker,
      ← h.flat.sp_inf_zero (h.flat.d_ker _) (h.flat.d_ker _)]
  change R.sp _ ((B.gen ν μ).ker ⊓ (B.gen ν τ).ker) a b = ⊥
  rw [h.crt g j k e l, R.sp_bot]

lemma own (a b) (g : Fit D ν) (j : Fit D μ) (k : Fit D τ)
    (p : ν ≤ μ) (q : μ ≤ τ) (same : μ v.val.p = ν v.val.p)
    {w} (hw : 0 ≤ w) (e : τ - μ = Finsupp.single v.val.p w) :
    (B.atWin v a b μ τ).ker =
      (B.atWin v a b ν μ).push (R.sp v.val (B.digit ν v.val.p w) a b) := by
  have total : w + μ.total = τ.total := by
    rw [← Digits.total_single v.val.p w, ← e, ← Digits.total_add, sub_add_cancel]
  have le : w ≤ wide D μ := le_sub_iff_add_le.mpr (total.le.trans k.2)
  have d := h.d_digit g v.val.p hw (le.trans (sub_le_sub_left (Digits.total_mono p) D))
  rw [h.at_ker v a b j k q, e, h.single j _ hw, ← h.push_digit g j p same hw le]
  exact h.flat.sp_push_zero (B.proj ν μ) d v.val a b

end Law
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig
