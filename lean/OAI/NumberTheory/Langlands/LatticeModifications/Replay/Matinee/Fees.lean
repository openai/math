module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee.Size
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Signal
import Mathlib.Tactic.FieldSimp

/-! # Motion, aperture, and trial budgets -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee

open Recording Obstruction Filter

/-- After receipt of positivity and trial data. -/
structure Fits (H u M w c gain cost r : ℝ) (n j : ℕ)
    (q : Params) (b : ℕ) (N trim : ℝ) : Prop where
  valid : q.Valid
  tiny : q.Tiny j
  k : ∃ k : ℕ, q.K = k
  rows_eq : q.R = rows b
  gap : 1 / q.H + 4 * H * (u + 100 * (2 * √q.K) * √trim) ≤ 1 / H
  upper : H ≤ q.H
  tilt : q.δ = δcube n j
  aperture : 128 ≤ N
  base : 64 ≤ q.H
  slope : 64 + 2*N ≤ q.S
  cheap : 2*q.S*cost / r ≤ q.H^2
  signal : q.H^32 ≤ (gain/c/r)*√q.K
  trim_nn : 0 ≤ trim
  fruit : cost ≤ N * (trim * r)
  toll_nn : 0 ≤ toll b H q.K
  bits_le : (bits n + 1 : ℝ) * toll b H q.K ≤ w
  scale : 2 * √q.K ≤ M

/-- Ahead of the final PP-size bound. -/
structure Rates (H Z u M c gain cost ρ : ℝ) : Prop where
  floor_pos : 0 < ρ
  floor {r} : gain ≤ 49*r + 2*cost → ρ ≤ r
  limit {r} : ρ ≤ r → 5 ≤ M*r
  fits (w : ℝ) (b₀ : ℕ) : 0 < w → ∀ᶠ n in atTop, ∀ j (r : ℝ),
    ρ ≤ r → r ≤ Z → ∃ q b N trim, b₀ ≤ b ∧ Fits H u M w c gain cost r n j q b N trim

private lemma little {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ z : ℝ, 0 < z ∧ z * x ≤ y :=
  ⟨y/x, by positivity, le_of_eq (div_mul_cancel₀ _ hx.ne')⟩

private lemma trim_cost {D B N r cost z : ℝ} (hn : 0 < N) (hr : 0 < r) (hc : 0 ≤ cost)
    (hz : 0 < z) (h : N ≤ B*r) (h₁ : cost * B ≤ z^2) (h₂ : cost * B ≤ D^2/8) :
    ∃ trim : ℝ, 0 ≤ trim ∧ N * √trim = z ∧ cost ≤ N * (trim * r) ∧
      2*(4*N)*cost/r ≤ D^2 := by
  refine ⟨(z/N)^2, sq_nonneg _, ?_, ?_, ?_⟩
  · rw [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hn.ne']
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left h hc, mul_le_mul_of_nonneg_right h₁ hr.le]
  · rw [div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left h hc, mul_le_mul_of_nonneg_right h₂ hr.le]

private lemma apertures {D c g ρ : ℝ}
    (hd : 0 < D) (hc : 0 < c) (hg : 0 < g) (hp : 0 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ gain r : ℝ, g ≤ gain → ρ ≤ r →
      ∃ l : ℕ, D ≤ l ∧ (l : ℝ) ≤ B*r ∧ D^32 ≤ (gain/c/r) * l := by
  obtain ⟨A,da,ca⟩ : ∃ A, D/ρ ≤ A ∧ D^32*c/g ≤ A := ⟨_,le_max_left ..,le_max_right ..⟩
  have ha : 0 < A := lt_of_lt_of_le (by positivity) da
  refine ⟨A + 1/ρ,by positivity,?_⟩
  intro gain r hgain hr
  have rp := hp.trans_le hr
  let l := ⌈A*r⌉₊
  have lo : A*r ≤ (l:ℝ) := Nat.le_ceil _
  refine ⟨l, ((div_le_iff₀ hp).mp da).trans ((mul_le_mul_of_nonneg_left hr ha.le).trans lo), ?_,?_⟩
  · rw [add_mul, div_mul_eq_mul_div, one_mul]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans
      (by gcongr; exact (one_le_div hp).mpr hr)
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp ca) rp.le,
      mul_le_mul_of_nonneg_right lo hg.le,
      mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α := ℝ) l)]

private lemma pick {g B z D : ℝ} (hg : 0 < g) (hb : 0 < B) (hz : 0 < z) (hd : 0 < D) :
    ∃ ε : ℝ, Small ε ∧ g/2 ≤ g - 5001*ε ∧
      (∀ r : ℝ, g-5001*ε ≤ 49*r + 2*(5000*ε) → g/100 ≤ r) ∧
      5000*ε * B ≤ z^2 ∧ 5000*ε * B ≤ D^2/8 := by
  obtain ⟨x,hx,h⟩ := little (show 0 < 5000*B by positivity)
    (show 0 < min (z^2) (D^2/8) by positivity)
  let ε := min x (min (1/65536) (g/50000))
  have ex : ε ≤ x := min_le_left ..
  obtain ⟨ea,eb⟩ := le_min_iff.mp (min_le_right x (min (1/65536) (g/50000)))
  change ε ≤ _ at ea eb
  refine ⟨ε,⟨by unfold ε; positivity,ea⟩, by linarith only [eb,hg], ?_, ?_⟩
  · intro r k; linarith only [eb,hg,k]
  · exact le_min_iff.mp (le_trans (by
      linarith only [mul_le_mul_of_nonneg_right ex hb.le]) h)

lemma rates {H c g : ℝ} (hh : 0 < H) (hc : 0 < c) (hg : 0 < g) :
    ∃ ε : ℝ, Small ε ∧ ∀ Z : ℝ, ∃ u M ρ : ℝ, 0 < u ∧ 0 ≤ M ∧
      Rates H Z u M c (g - 5001*ε) (5000*ε) ρ := by
  obtain ⟨D,hd,hD⟩ : ∃ D, (128:ℝ) ≤ D ∧ H < D := ⟨128+H, by linarith, by linarith⟩
  have d := hh.trans hD
  have d' : 64 ≤ D := by linarith only [hd]
  obtain ⟨u,hu,h⟩ := little (show 0 < 4*H*201 by positivity)
    (sub_pos.mpr (one_div_lt_one_div_of_lt hh hD))
  let ρ := g/100
  have hp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨B,hB,ap⟩ := apertures d hc (half_pos hg) hp
  obtain ⟨ε,se,eg,lo,c1,c2⟩ := pick hg hB hu d
  refine ⟨ε,se,fun Z => ?_⟩
  obtain ⟨M,hm,hz⟩ : ∃ M, 5/ρ ≤ M ∧ 2*(B*Z) ≤ M := ⟨_,le_max_left ..,le_max_right ..⟩
  have m : 0 ≤ M := le_trans (by positivity) hm
  refine ⟨u,M,ρ,hu,m,hp,fun {_} => lo _, ?_, ?_⟩
  · exact fun hr => ((div_le_iff₀ hp).mp hm).trans (mul_le_mul_of_nonneg_left hr m)
  intro w b₀ hw
  filter_upwards [size b₀ (B*Z) d' hh.le hw] with n hn
  intro j r hr hi
  obtain ⟨l,dl,le,sig⟩ := ap _ r eg hr
  have hl := d.trans_le dl
  have lv := le.trans (mul_le_mul_of_nonneg_left hi hB.le)
  obtain ⟨trim,ht,eqt,fee,ch⟩ :=
    trim_cost hl (hp.trans_le hr) (mul_nonneg (by norm_num) se.1.le) hu le c1 c2
  obtain ⟨q,b,hb,v,tiny,row,tilt,k,e,s,p,t⟩ := hn l dl lv j
  have sqk : √q.K = l := by rw [k, Real.sqrt_sq hl.le]
  refine ⟨q,b,l,trim,hb,v,tiny,⟨l^2,by rw [k,Nat.cast_pow]⟩,row,?_,by rw [e]; exact hD.le,
    tilt,hd.trans dl,d'.trans_eq e.symm,?_,?_,?_,ht,fee,p,t,?_⟩
  · rw [sqk,e, show 100 * (2 * (l:ℝ)) * √trim = 200 * u by linarith only [eqt]]
    linarith only [h]
  · rw [s]
    linarith only [d',dl]
  · rwa [s,e]
  · rwa [e,sqk]
  · rw [sqk]
    linarith only [lv,hz]

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee
