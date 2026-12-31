module

public import OAI.ArithmeticGeometry.Langlands.Pack.Spill
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Gathering arithmetic estimates. Unit mass summed independently of window. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split

open Filter Real

open PNT ArithmeticGeometry.Langlands.Pack

def Light (s : Set Nat.Primes) : Prop :=
  ∃ C : ℝ, ∀ t : Finset Nat.Primes, ↑t ⊆ s → mass t ≤ C

lemma Light.empty : Light ∅ := by
  refine ⟨0,fun t ht => ?_⟩
  have : t = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp ht)
  simp [this,mass]

lemma Light.union {s t : Set Nat.Primes} (hs : Light s) (ht : Light t) : Light (s ∪ t) := by
  classical
  obtain ⟨C,h⟩ := hs
  obtain ⟨D,g⟩ := ht
  refine ⟨C+D,fun u hu => ?_⟩
  rw [mass,← Finset.sum_filter_add_sum_filter_not u (· ∈ s)]
  exact add_le_add (h _ fun p hp => (Finset.mem_filter.mp hp).2) (g _ fun p hp =>
    (hu (Finset.mem_filter.mp hp).1).resolve_left (Finset.mem_filter.mp hp).2)

lemma mass_mono {s t : Finset Nat.Primes} (h : s ⊆ t) : mass s ≤ mass t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ =>
    div_nonneg (primes.L_pos p).le (by positivity)

lemma Light.of_decay {s : Set Nat.Primes} {ε : ℝ} (e : 0 < ε)
    (h : ∀ᶠ T in atTop, ∃ exc : Finset Nat.Primes, mass exc ≤ exp (-ε*T) ∧
      ∀ p ∈ band T (T+1), p ∉ exc → p ∉ s) : Light s := by
  obtain ⟨N,k⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
  let cost (n : ℕ) := if N ≤ n then exp (-ε)^n else mass (band n (n+1))
  have sum : Summable cost :=
    (summable_congr_atTop (g₁ := fun n => exp (-ε)^n) (by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact ite_eq_left hn)).mpr (summable_geometric_of_lt_one (exp_pos _).le
        (exp_lt_one_iff.mpr (by linarith)))
  refine ⟨∑' n, cost n, fun t ht => ?_⟩
  let f (p : Nat.Primes) := ⌊primes.L p⌋₊
  have pos (n : ℕ) : 0 ≤ cost n := by
    unfold cost
    split
    · positivity
    · exact Finset.sum_nonneg fun p _ => div_nonneg (primes.L_pos p).le (by positivity)
  apply le_trans _ (sum.sum_le_tsum (t.image f) (fun n _ => pos n))
  rw [mass,← Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem f hp)]
  refine Finset.sum_le_sum fun n _ => ?_
  have sub : {p ∈ t | f p = n} ⊆ band n (n+1) := by
    intro p hp
    obtain ⟨_,rfl⟩ := Finset.mem_filter.mp hp
    exact mem_band.mpr ⟨Nat.floor_le (primes.L_pos p).le,(Nat.lt_floor_add_one _).le⟩
  unfold cost
  split
  · next hn =>
      rw [← exp_nat_mul,mul_comm]
      obtain ⟨exc,b,u⟩ := k n hn
      refine (mass_mono ?_).trans b
      intro p hp
      by_contra h'
      exact u p (sub hp) h' (ht (Finset.mem_filter.mp hp).1)
  · exact mass_mono sub

variable {K : Type} [NormedField K] [CharZero K]

def bound (C : ℝ) (m : ℕ) (p : Nat.Primes) := exp (C * (1 + primes.L p)^m)

lemma bound_mono {C C' : ℝ} {m m' : ℕ} (hc : 0 < C) (g : C ≤ C') (k : m ≤ m')
    (p : Nat.Primes) : bound C m p ≤ bound C' m' p := by
  have := primes.L_pos p
  unfold bound
  gcongr
  all_goals linarith

def Fine (E : IntermediateField ℚ K) (H : ℝ) (x : K) : Prop :=
  ∃ y : E, (y : K) = x ∧
    (∀ σ : E →ₐ[ℚ] ℂ, ‖σ y‖ ≤ H) ∧
    ∃ d : ℕ, 0 < d ∧ d ≤ H ∧ IsIntegral ℤ (d*x)

lemma Fine.mono {E F : IntermediateField ℚ K} {H H' : ℝ} {x : K}
    (g : Fine E H x) (sub : E ≤ F) (le : H ≤ H') : Fine F H' x := by
  obtain ⟨y,rfl,j,d,a,b,c⟩ := g
  let i := IntermediateField.inclusion sub
  exact ⟨i y,rfl,fun σ => (j (σ.comp i)).trans le,d,a,b.trans le,c⟩

lemma Fine.neg {E : IntermediateField ℚ K} {H} {x} (g : Fine E H x) : Fine E H (-x) := by
  obtain ⟨y,rfl,j,d,a,b,c⟩ := g
  exact ⟨-y,rfl,fun σ => by rw [map_neg,norm_neg]; exact j σ,d,a,b,by rw [mul_neg]; exact c.neg⟩

lemma Fine.zero (E : IntermediateField ℚ K) {H} (h : 1 ≤ H) : Fine E H 0 := by
  refine ⟨0,rfl,fun σ => by rw [map_zero,norm_zero]; linarith,1,Nat.one_pos,by simpa,?_⟩
  rw [mul_zero]
  exact isIntegral_zero

omit [CharZero K] in
lemma raise_d {d e : ℕ} {x : K} (h : IsIntegral ℤ (d*x)) (g : d ∣ e) :
    IsIntegral ℤ (e*x) := by
  obtain ⟨u,rfl⟩ := g
  rw [Nat.cast_mul,mul_comm (d : K),mul_assoc]
  exact (isIntegral_natCast _).mul h

def Nice (s : Nat.Primes → Set K) : Prop :=
  ∃ (E : IntermediateField ℚ K) (C : ℝ) (m d : ℕ) (exc : Set Nat.Primes),
    FiniteDimensional ℚ E ∧ 0 < C ∧ 0 < d ∧ Light exc ∧
    ∀ p x, x ∈ s p → Fine E (bound C m p) x ∧
      (p ∉ exc → IsIntegral ℤ (d*x))

lemma Nice.empty : Nice (fun _ => (∅ : Set K)) :=
  ⟨⊥,1,0,1,∅,inferInstance,zero_lt_one,Nat.one_pos,.empty,fun _ _ e => e.elim⟩

lemma Nice.trace {s : Seq K} (g : FieldTrace s) :
    Nice (fun p => {s p 1}) := by
  obtain ⟨⟨E,C,m,f,hc,h⟩,d,ε,hd,e,k⟩ := g
  refine ⟨E,C,m,d,{p | ¬ IsIntegral ℤ (d*s p 1)},f,hc,hd,?_,?_⟩
  · apply Light.of_decay e
    simpa using k
  · rintro p x (rfl : x = _)
    exact ⟨h p,not_not.mp⟩

variable {s t : Nat.Primes → Set K}

lemma Nice.union (g : Nice s) (k : Nice t) : Nice (fun p => s p ∪ t p) := by
  obtain ⟨E,C,m,d,exc,f,c,pos,j,h⟩ := g
  obtain ⟨F,C',m',d',exc',f',c',pos',j',h'⟩ := k
  refine ⟨E ⊔ F,max C C',max m m',d*d',exc ∪ exc',inferInstance,c.trans_le (le_max_left ..),
    Nat.mul_pos pos pos',j.union j',?_⟩
  rintro p x (a | b)
  · obtain ⟨u,v⟩ := h p x a
    exact ⟨u.mono le_sup_left (bound_mono c (le_max_left ..) (le_max_left ..) p),
      fun e => raise_d (v (fun l => e (.inl l))) (dvd_mul_right ..)⟩
  · obtain ⟨u,v⟩ := h' p x b
    exact ⟨u.mono le_sup_right (bound_mono c' (le_max_right ..) (le_max_right ..) p),
      fun e => raise_d (v (fun r => e (.inr r))) (dvd_mul_left ..)⟩

lemma Nice.iUnion {ι : Type} [Finite ι] {f : ι → Nat.Primes → Set K}
    (g : ∀ i, Nice (f i)) : Nice (fun p => ⋃ i, f i p) := by
  classical
  let := Fintype.ofFinite ι
  suffices h : ∀ u : Finset ι, Nice (fun p => ⋃ i ∈ u, f i p) by simpa using h Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using (Nice.empty (K := K))
  | insert i u _ ih => simpa using (g i).union ih

lemma Nice.select (g : Nice s)
    (k : ∀ p x, x ∈ t p → x = 0 ∨ ∃ y ∈ s p, x = y ∨ x = -y) : Nice t := by
  obtain ⟨E,C,m,d,exc,f,c,pos,j,h⟩ := g
  refine ⟨E,C,m,d,exc,f,c,pos,j,?_⟩
  intro p x hx
  rcases k p x hx with rfl | ⟨y,hy,rfl|rfl⟩
  · have := primes.L_pos p
    exact ⟨Fine.zero _ (one_le_exp_iff.mpr (by positivity)),
      fun _ => by rw [mul_zero]; exact isIntegral_zero⟩
  · exact h p _ hy
  · rw [mul_neg]
    exact ⟨(h p y hy).1.neg,fun e => ((h p y hy).2 e).neg⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split
