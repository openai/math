module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Route
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Whirl.Toll
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.API
public import OAI.NumberTheory.Langlands.DiscriminantBound

/-!
# Sparse stage budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Whirl Sparse Restr Real _root_.Filter

def stretch (p : ℕ) [Fact p.Prime] (K₀ : GField) : ℝ :=
  (light p K₀).inertiaDeg ℚ * log p

structure Port (p : ℕ) [Fact p.Prime] (K₀ K : GField) (ε δ L : ℝ) (m : ℕ) where
  r : Request K K
  v : r.V
  visible : v.val = light p K
  free : r.world.addr v = none
  bad : Finset Nat.Primes
  setup : Setup r (T m) bad
  le : K₀ ≤ K
  degree : K.d ≤ p ^ (m ^ 3)
  depth : p ^ (4*m) ∣ (light p K).relE le
  stretch_eq : L = stretch p K₀
  permit {z} : z ≤ m → m ≤ z^2 → Permit p L m z
  root : log (NumberField.rootDiscr K) ≤ T m
  diff : log p + log K.d ≤ T m / 2
  low : lowOrder K₀ ≤ T m
  norm : 1 / T m + 10000 * lowOrder K₀ * δ ≤ min ε (1/2)
  norm' : 1 / T m ≤ ε
  L_le : L ≤ T m
  ratio_le : K₀.d / L ≤ T m
  n : ℕ
  pos : 0 < n
  fine : L / n ≤ 1/16
  count : (n : ℝ) ≤ T m

variable {p : ℕ} [Fact p.Prime] {K₀ K : GField} {ε δ L : ℝ} {m : ℕ}

lemma stretch_pos (p : ℕ) [Fact p.Prime] (K₀ : GField) : 0 < stretch p K₀ :=
  mul_pos (Nat.cast_pos.mpr (FinPlace.inertiaDeg_pos ..)) (log_pos (p_one _))

private lemma logBudget (p : ℕ) [Fact p.Prime] (d : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : GField), K.d ≤ p ^ (m ^ 3) → log K.d + d ≤ T m / 2 := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h.eventually (eventually_ge_atTop (4 * log p)),
    T_top.eventually (eventually_ge_atTop (4*d))] with m hm hd K hk
  have hd' := log_le_log (Nat.cast_pos.mpr K.d_pos) (Nat.cast_le.mpr hk)
  rw [Nat.cast_pow, log_pow, Nat.cast_pow] at hd'
  unfold T at *
  nlinarith only [hd, hd', mul_le_mul_of_nonneg_left hm
    (pow_nonneg (Nat.cast_nonneg m) 3)]

private lemma root_le [PNT.DiscBound] {bad} (D : Dock p K₀ bad m K) :
    log (NumberField.rootDiscr K) ≤ log K.d + ∑ q ∈ bad, log q.val := by
  have hu : UnramifiedOutside K bad := fun v hv => by
    simpa only [Equiv.symm_apply_apply] using D.unram (FinPlace.ratEquiv v) hv
  have hlog : log (NumberField.rootDiscr K) = PNT.logRD K := by
    rw [NumberField.rootDiscr_def, Int.cast_abs, log_rpow, PNT.logRD, div_eq_inv_mul]
    exact abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  rw [hlog]
  exact PNT.DiscBound.upper hu

private lemma avoid (bad : Finset Nat.Primes) : ∃ q : Nat.Primes, 29 ≤ q.val ∧ q ∉ bad := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (bad.sup Subtype.val + 29)
  exact ⟨⟨q,hp⟩, (by omega : 29 ≤ q), fun hb => by
    have : q ≤ bad.sup Subtype.val := Finset.le_sup (f := Subtype.val) hb
    omega⟩

/-- At large stages fit all the fixed coarse parameters. -/
theorem ports [PNT.DiscBound] (p : ℕ) [Fact p.Prime] (K₀ : GField) (bad : Finset Nat.Primes)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ K, Dock p K₀ bad m K →
      Nonempty (Port p K₀ K ε δ (stretch p K₀) m) := by
  let L := stretch p K₀
  have : 0 < L := stretch_pos ..
  let half := min ε (1/2) / 2
  have hp : 0 < half := by unfold half; positivity
  have hd : 0 < 10000 * lowOrder K₀ :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (one_le_lowOrder _))
  refine ⟨_, div_pos hp hd, ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * L)
  have hn' := (mul_pos (by norm_num) this).trans hn
  obtain ⟨q,hq,qgood⟩ := avoid bad
  have top (x : ℝ) := T_top.eventually (eventually_ge_atTop x)
  filter_upwards [permits p L, top (logPrime q), top (insert q bad).card,
    top 1, top (lowOrder K₀), top (1/half), top L, top (K₀.d / L), top n,
    logBudget p (log p), logBudget p (∑ q ∈ bad, log q.val)]
      with m permit plog pc ht hm ha hl hr hc hlog hroot K D
  have ht' := zero_lt_one.trans_le ht
  have hh := (one_div_le ht' hp).mpr ha
  let r : Request K K := ⟨le_rfl, insert (light p K).p (Incidence.need K (T m)), ∅, q⟩
  let v : r.V := ⟨light p K, (r.mem_places _).mpr (Finset.mem_insert_self ..)⟩
  have hs : Setup r (T m) (insert q bad) :=
    ⟨⟨hq,D.unram _ qgood⟩, plog, Finset.subset_insert _ _,
      fun _ ht => D.unram _ (mt (Finset.mem_insert_of_mem) ht),
      Finset.mem_insert_self .., pc⟩
  refine ⟨⟨r,v,rfl,?_,_,hs,D.le,D.degree,D.depth,rfl,permit _,
    ?_,?_,hm,?_,?_,hl,hr,n,Nat.cast_pos.mp hn',?_,hc⟩⟩
  · simp [Request.world, Request.addr, r]
  · exact (root_le D).trans ((hroot _ D.degree).trans (half_le_self ht'.le))
  · rw [add_comm]; exact hlog _ D.degree
  · rw [mul_div_cancel₀ _ hd.ne']
    exact (add_le_add_left hh _).trans (by unfold half; rw [add_halves])
  · exact hh.trans ((div_le_self (by positivity) (by norm_num)).trans (min_le_left ..))
  · rw [div_le_iff₀ hn']
    linarith only [hn]

namespace Port

variable (P : Port p K₀ K ε δ L m)
include P

lemma permit_m : Permit p L m m := P.permit le_rfl (Nat.le_self_pow (by decide) _)

lemma pos_L : 0 < L := by rw [P.stretch_eq]; exact stretch_pos ..

lemma prime : P.v.val.p.val = p := by rw [P.visible, light, K.p_visible]

lemma incl : GField.incl P.r.le = RingHom.id _ := LField.incl_refl _

lemma place : P.r.place P.v = light p K := by
  rw [Request.place, P.visible, P.incl, FinPlace.restrict_id]

lemma decomp (g : Gp p) : sail K g ∈ (P.r.place P.v).decomp ℚ := by
  rw [P.place]
  exact K.localProj_decomp _ _

end Port
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
