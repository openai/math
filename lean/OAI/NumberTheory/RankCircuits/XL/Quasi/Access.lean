module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Promote
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Affine

/-!
# Feeding the capacity machine
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries OAI.NumberTheory.Transcendence.Exponential.ME CongruenceSubgroup _root_.OAI.NumberTheory.RankCircuits.XL.Quasi.Frame EisensteinSeries

lemma Growth.moderate {x : ZSer} {d : ℕ} (hx : Growth x d) :
    ∃ f, Shows 1 (castS x) f ∧ Moderate f := by
  refine Moderate.expansion _ d (fun n => ?_)
  rw [coeff_castS,Complex.norm_intCast]
  exact_mod_cast hx n

lemma RoughHecke.grows {B : ℕ} {a : ℕ → ℤ} (h : RoughHecke B a) : ∃ d, Growth (PowerSeries.mk a) d := by
  obtain ⟨d,k⟩ := h.growth
  exact ⟨d,fun n => by rw [coeff_mk]; exact (k n).trans (by gcongr; omega)⟩

private lemma eis_grows (w : ℕ) (c : ℤ) (hc : |c| ≤ 2^9) :
    Growth (mk (eisCoeff w c)) (9 + (w+1)) := by
  intro n
  rw [coeff_mk,eisCoeff]
  split
  · rw [abs_one]; exact one_le_pow₀ (by omega)
  · rw [abs_mul,Nat.abs_cast,pow_add]
    have b : (ArithmeticFunction.sigma w n : ℤ) ≤ (n:ℤ)^(w+1) := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ w n
    exact mul_le_mul (hc.trans (by gcongr; omega)) (b.trans (by gcongr; omega))
      (by positivity) (by positivity)

lemma anomaly_grows : Growth anomaly 11 := eis_grows 1 _ (by norm_num)

lemma tower_grows : Growth tower 41 := by
  have h : Growth a4 13 := eis_grows 3 _ (by norm_num)
  rw [tower,pow_succ,sq]
  exact ((h.mul h).mul h).mono (by decide)

lemma disc_grows : Growth disc 42 := by
  have h : Growth a6 15 := eis_grows 5 _ (by norm_num)
  rw [disc,sq]
  exact tower_grows.sub ((h.mul h).mono (by decide))

lemma e2_moderate : Moderate E2 := by
  obtain ⟨f,hf,m⟩ := anomaly_grows.moderate
  rw [cast_anomaly] at hf
  exact (hf.unique shows_e2) ▸ m

lemma Aff.tower_sub (u : Aff) : u.sub (castS tower) ∈ hol u.level 12 :=
  u.sub_hol (tower_hol 1) tower_grows.moderate

lemma Aff.disc_sub (u : Aff) : u.sub (castS disc) ∈ hol u.level 12 :=
  u.sub_hol (disc_hol 1) disc_grows.moderate

lemma hol_mono {N M w : ℕ} (h : N ∣ M) : hol N w ≤ hol M w := by
  rintro _ ⟨f,hf⟩
  have le : Γ(M) ≤ Γ(N) := by
    intro x hx
    rw [Gamma_mem] at hx ⊢
    obtain ⟨a,b,c,d⟩ := hx
    let r := ZMod.castHom h (ZMod N)
    exact ⟨by simpa using congrArg r a, by simpa using congrArg r b,
      by simpa using congrArg r c, by simpa using congrArg r d⟩
  exact ⟨weaken f (Subgroup.map_mono le),hf⟩

lemma qm_mono {N M w : ℕ} (h : N ∣ M) : qm N w ≤ qm M w := by
  apply Submodule.span_mono
  rintro _ ⟨n,k,rfl,f,hf,rfl⟩
  exact ⟨n,k,rfl,f,hol_mono h hf,rfl⟩

lemma Gauge.anchor (g : Gauge) (h : g.L ∣ g.N) : g.Anchor 42 := by
  let u := Aff.dil g.L g.hL
  have level : u.level ∣ g.N := by simpa [u,Aff.level,Aff.dil] using h
  constructor
  · apply Price.of_qm (by decide) (anomaly_grows.mono (by decide))
    rw [cast_anomaly, ← Aff.sub_dil]
    exact qm_mono level (u.sub_qm e2_moderate)
  · apply Price.of_qm (by decide) (tower_grows.mono (by decide))
    rw [← Aff.sub_dil]
    exact hol_le_qm (hol_mono level u.tower_sub)
  · apply Price.of_qm (by decide) disc_grows
    rw [← Aff.sub_dil]
    exact hol_le_qm (hol_mono level u.disc_sub)

lemma Gauge.consume (g : Gauge) (x : ZSer) (d N C : ℕ) (h : 2 ≤ d)
    (hx : Growth x d) (hn : N ∣ g.N) (hc : C ≤ g.C)
    (ha : ∀ r, 0 < r → ApproxAt g.p g.v N g.D r (C*r)
      (expand g.L g.hL (castS x))) :
    g.Price 2 x d := by
  refine ⟨h,hx,g.wrap_integral _ _,fun m => ?_⟩
  obtain ⟨Q,hQ,e⟩ := ha (m+1) (Nat.succ_pos _)
  let s := Finset.range (C*(m+1)+1)
  refine ⟨∑ w ∈ s, g.scale w (Q w), Submodule.sum_mem _ (fun w hw => ?_), fun i n => ?_⟩
  · exact scale_mem (qm_mono hn (hQ w))
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)).trans (Nat.mul_le_mul hc (by omega)))
  · rw [mem_ball,Pi.sub_apply,Finset.sum_apply]
    exact e (g.u i) (by unfold u; omega) (by simp [u, Nat.ModEq]) n

theorem relation {p : Nat.Primes} {v : AbsoluteValue ℂ ℝ} {B : ℕ} {a : ℕ → ℤ}
    (hv : IsNonarchimedean v)
    (hp : v p.val = (p.val:ℝ)⁻¹)
    (h : RoughHecke B a) (ha : Approx p v a) :
    ∃ (w : ℕ) (t : Pack), t.Homog 2 w ∧ t.Irred (mk a) := by
  obtain ⟨d,hd⟩ := h.grows
  obtain ⟨L,hL,N,D,C,hN,hD,approx⟩ := ha
  let g : Gauge := ⟨v,p,hv,hp,N*L,D,L,C+1,mul_pos hN (Nat.pos_of_ne_zero hL),hD,hL,by omega⟩
  refine Gauge.capacity (g.anchor (dvd_mul_left L N))
    (g.consume (mk a) (d+2) N C (by omega) (hd.mono (by omega))
      (dvd_mul_right N L) (Nat.le_succ C) ?_)
  rw [castS_mk]
  exact approx

end OAI.NumberTheory.RankCircuits.XL.Quasi
