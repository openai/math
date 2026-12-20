module
public import OAI.NumberTheory.RankCircuits.EC.Postage
public import OAI.NumberTheory.RankCircuits.EC.Guard

/-!
# Price arithmetic on Ω at a job

A quote at n coins + t real Arch price certifies also field
membership, nonzero, test units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

open Real

variable {E : Env}

structure Quote (J : Job E) (n : ℕ) (t : ℝ) (x : ℂ) : Prop where
  mem : x ∈ J.S
  ne : x ≠ 0
  unit : ∀ {p}, J.Test p → ∀ e : ℂ ≃+* Cp p, (World.fin e).v x = 1
  bound : ∀ w : World, w.v x ≤ w.loss (exp t) * J.coin w ^ n

variable {J : Job E} {n m : ℕ} {s t : ℝ} {x y : ℂ}

/- Helper to avoid exponent automation on opaque variables. -/
lemma Quote.mono (h : J.Quote n s x) (a : n ≤ m) (b : s ≤ t) :
    J.Quote m t x := by
  refine { h with bound := fun w ↦ (h.bound w).trans ?_ }
  exact mul_le_mul (by mist only [b]) (pow_le_pow_right₀ (J.one_le_coin w) a)
    (pow_nonneg ((J.one_le_coin w).trans' zero_le_one) _) (by mist only)

lemma Quote.mul (h : J.Quote n s x) (g : J.Quote m t y) :
    J.Quote (n+m) (s+t) (x*y) where
  mem := J.S.mul_mem h.mem g.mem
  ne := mul_ne_zero h.ne g.ne
  unit hp e := by rw [map_mul,h.unit hp,g.unit hp,one_mul]
  bound w := by
    rw [pow_add]
    mist only [h.bound w,g.bound w]

lemma Quote.div (h : J.Quote n s x) (g : J.Quote m 0 y⁻¹) :
    J.Quote (n+m) s (x/y) := by simpa [div_eq_mul_inv] using h.mul g

lemma Quote.mul_left (h : J.Quote n s x) (g : J.Quote 0 0 y) :
    J.Quote n s (y*x) := by simpa using g.mul h

lemma Quote.mul_right (h : J.Quote n s x) (g : J.Quote 0 0 y) :
    J.Quote n s (x*y) := by simpa using h.mul g

lemma Quote.stamp {x : J.K} (h : J.Quote n s (J.incl x)) (a : n ≤ 100 := by decide) :
    J.Stamp s x := J.stamp h.ne (h.mono a le_rfl).bound h.unit

lemma Quote.read (h : J.Quote n s x) (a : n ≤ 100 := by decide) :
    J.Stamp s (J.read x) := Quote.stamp (by rwa [J.incl_read h.mem]) a

lemma quote_unit (J : Job E) (m : x ∈ J.S) (u : ∀ w : World, w.v x = 1) :
    J.Quote 0 0 x :=
  ⟨m,by intro e; simpa [e] using u (.inf 1),
   fun _ _ ↦ u _,fun w ↦ by rw [u]; mist only⟩

lemma Test.coin {p : Nat.Primes} (h : J.Test p) (e : ℂ ≃+* Cp p) : J.coin (.fin e) = 1 := by
  rw [Job.coin,E.allow_fin,ite_eq_right h.1]

variable {z u : Z}

lemma quote_phase (hz : pr z ∈ J.full) (hu : pr u ∈ J.full) : J.Quote 0 0 (phase z u) :=
  J.quote_unit (J.phase_mem hz hu) (fun w ↦ w.v_phase ..)

lemma Buoy.quote_sigma (h : J.Buoy (pr z)) :
    J.Quote 1 (E.height (pr z)) (E.T.sigma z) where
  mem := J.sigma_mem h.full
  ne := (E.T.sigma_eq_zero _).not.mpr h.ne
  unit hp e := by rw [E.metric,h.delta hp,E.logN_fin e h.full,exp_zero,mul_one]
  bound w := by rw [E.metric,E.logN_level w h.full]; mist only

lemma Buoy.quote_psi (h : J.Buoy (pr u + pr z)) (hu : pr u ∈ J.full) :
    J.Quote 1 (E.height (pr u + pr z)) (E.T.psi z u) := by
  have hz : pr z ∈ J.full := by simpa using J.full.sub_mem h.full hu
  rw [Theta.psi,←map_add]
  exact (Buoy.quote_sigma (by rwa [map_add])).mul_right (quote_phase hz hu)

lemma Buoy.quote_inv (h : J.Buoy (pr z)) (t : IsOfFinAddOrder (pr z)) :
    J.Quote 2 0 (E.T.sigma z)⁻¹ where
  mem := J.S.inv_mem h.quote_sigma.mem
  ne := inv_ne_zero h.quote_sigma.ne
  unit hp e := by rw [map_inv₀,h.quote_sigma.unit hp,inv_one]
  bound w := by
    rw [map_inv₀,E.metric,E.logN_tors w t]
    mist only [J.delta_grid w (E.grid_of_level h.full t) h.ne]

lemma Buoy.quote_psi_inv (h : J.Buoy (pr u + pr z)) (hu : pr u ∈ J.full)
    (t : IsOfFinAddOrder (pr u + pr z)) :
    J.Quote 2 0 (E.T.psi z u)⁻¹ := by
  have hz : pr z ∈ J.full := by simpa using J.full.sub_mem h.full hu
  rw [Theta.psi,mul_inv,←phase.neg_left]
  rw [←map_add] at h t
  exact (h.quote_inv t).mul_right
    (quote_phase (by rw [map_neg]; exact J.full.neg_mem hz) hu)

lemma main_of_grid {P} (h : P ∈ grid J.mainN) : P ∈ J.main := E.grid_level _ h

lemma Buoy.quote_at (h : J.Buoy (pr z)) (hu : pr u ∈ grid J.mainN) :
    J.Quote 1 (E.height (pr z)) (E.T.psi z u) := by
  have m := main_of_grid hu
  have s := (h.add_left m).quote_psi (J.main_full m)
  rwa [add_comm (pr u),E.height_add_tors _ (torsion_of_grid hu)] at s

lemma Buoy.inv_at (h : J.Buoy (pr z)) (t : IsOfFinAddOrder (pr z))
    (hu : pr u ∈ grid J.mainN) :
    J.Quote 2 0 (E.T.psi z u)⁻¹ :=
  (h.add_left (main_of_grid hu)).quote_psi_inv (J.main_full (main_of_grid hu))
    ((torsion_of_grid hu).add t)

end OAI.NumberTheory.RankCircuits.EC.Job
