module

public import OAI.NumberTheory.RankCircuits.Freeze.Geode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth
open Arena St


namespace Mine
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem exists_tiltPanel (u : n → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ P : Panel n, ∀ y, P.price y = (y ⬝ᵥ u)^2 + r*(y ⬝ᵥ y) := by
  have h := posSemidef_vecMulVec_self_star u
  rw [star_trivial] at h
  have k : (vecMulVec u u + r • (1 : Matrix n n ℝ)).PosDef :=
    PosDef.posSemidef_add h (PosDef.one.smul hr)
  refine ⟨⟨0,0,⟨_,k⟩⟩,fun y => ?_⟩
  simp [Panel.price,SPD.eval,add_mulVec,vecMulVec_mulVec,smul_mulVec,dotProduct_comm u y, sq]

theorem facet {x e : n → ℝ} (hx : x ≠ 0) (he : e ⬝ᵥ e = 1) (h : x ⬝ᵥ e = 0)
    {p q z : ℝ} (hp : 0 < p) (hz : q^2 < p^2*z) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Panel n, (0:Panel n).price (q • e) ≤ P.price (q • e) ∧
      P.price x ≤ z ∧ P.price (q • e - p • x) ≤ ε := by
  have xx : 0 < x ⬝ᵥ x := by simpa using (1:SPD n).eval_pos hx
  let u := e + (q/p/(x ⬝ᵥ x)) • x
  have eu : e ⬝ᵥ u = 1 := by simp [u,he,dotProduct_comm e x,h]
  have xu : x ⬝ᵥ u = q/p := by simp [u,h,xx.ne']
  let y := q • e - p • x
  have yy : 0 ≤ y ⬝ᵥ y := by simpa using (1:SPD n).eval_nonneg y
  have yu : y ⬝ᵥ u = 0 := by simp [y,eu,xu, mul_div_cancel₀ _ hp.ne']
  have g : 0 < z - (q/p)^2 := by field_simp; cash
  let a := (z-(q/p)^2)/(x ⬝ᵥ x)
  let b := ε/(y ⬝ᵥ y + 1)
  let r := min a b
  have hr : 0 < r := by unfold r a b; positivity
  obtain ⟨P,k⟩ := exists_tiltPanel u hr
  refine ⟨P,?_,?_,?_⟩
  · rw [Panel.price_smul,P.price_smul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [k,eu]
    simpa [Panel.price,he] using hr.le
  · rw [k,xu]; cash only [(le_div_iff₀ xx).mp (show r ≤ a from min_le_left ..)]
  · rw [k,yu]
    cash only [hr,(le_div_iff₀ (by positivity)).mp (show r ≤ b from min_le_right ..)]

theorem slope_limit {z S C : ℝ} (hz : 0 < z)
    (h : ∀ p q : ℕ, 0 < p → 0 < q → (q:ℝ)^2 < p^2*z →
       (q:ℝ)^2 * (5/2) ≤ (p^2+1)*z*S + C) :
    5/2 ≤ S := by
  by_contra! g
  let A := z*(5/2-S)
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨p,hp⟩ := exists_nat_gt (max (max (1/√z) 1) ((5*√z + |z*S+C|)/A))
  rw [max_lt_iff,max_lt_iff, div_lt_iff₀ (by positivity), div_lt_iff₀ ha] at hp
  let q := ⌈(p:ℝ)*√z - 1⌉₊
  have lo : (p:ℝ)*√z - 1 ≤ q := Nat.le_ceil _
  have hi : (q:ℝ) < p*√z := by simpa only [sub_add_cancel] using Nat.ceil_lt_add_one (sub_nonneg.mpr hp.1.1.le)
  have sz : ((p:ℝ)*√z)^2 = p^2*z := by rw [mul_pow,Real.sq_sqrt hz.le]
  have le : ((p:ℝ)*√z - 1)^2 ≤ (q:ℝ)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hp.1.1.le) lo _
  have k := h p q (by exact_mod_cast (zero_lt_one.trans hp.1.2))
    (Nat.ceil_pos.mpr (sub_pos.mpr hp.1.1)) (sz ▸ by gcongr)
  cash -zeta only [hp,k,sz,le,show A = z*(5/2-S) from rfl, (p:ℝ)^2]

end Mine
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
