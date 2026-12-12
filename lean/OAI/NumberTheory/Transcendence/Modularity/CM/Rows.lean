module

public import OAI.NumberTheory.Transcendence.Modularity.CM.Avatar

/-!
# Multiplicity-free indexing of Hecke theta coefficients

In an open quotient of the idèle group, we select precisely
one representative row per integral ideal coprime to a finite modulus
(via valuation nonnegativity plus pinning at ramified primes).
We'll need just how the active rows change under adding/removing a prime.
Meanwhile row indexing makes the periodicity of the partial theta
functions particularly transparent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CM

open Arith Arith.Local Filter

namespace FormChar

open Place NumberField FractionalIdeal
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] (θ : FormChar K)

def factor (w : Place K) : Subgroup w.Completionˣ :=
  w.subgroup ⊓ θ.fn.ker.comap (Idele.single w)

def box : Subgroup (Idele K) := Idele.box θ.factor

lemma factor_open (w : Place K) : IsOpen (θ.factor w : Set w.Completionˣ) :=
  w.isOpen_subgroup.inter (θ.smooth.preimage (Idele.continuous_single w))

lemma box_open : IsOpen (θ.box : Set (Idele K)) :=
  Idele.isOpen_box θ.factor_open
    ((Idele.eventually_single_le θ.smooth).mono fun _ h => le_inf le_rfl h)

lemma box_le : θ.box ≤ θ.fn.ker :=
  Idele.box_le (Subgroup.isClosed_of_isOpen _ θ.smooth) (fun _ => inf_le_right)

lemma almost_unram : ∀ᶠ v in cofinite, θ.Unram v :=
  eventually_iff_fin.mp (Idele.eventually_single_le θ.smooth)

abbrev Row := Idele K ⧸ θ.box

def row : Idele K →* θ.Row := QuotientGroup.mk' _

lemma row_surjective : Function.Surjective θ.row :=
  QuotientGroup.mk'_surjective _

def weight : θ.Row →* ℂˣ :=
  QuotientGroup.lift _ θ.fn θ.box_le

def point : (↥K)ˣ →* θ.Row :=
  θ.row.comp Idele.diag

lemma weight_point (x : (↥K)ˣ) : (θ.weight (θ.point x)).val = x.val.val :=
  θ.diag _

lemma point_injective : Function.Injective θ.point :=
  fun _ _ h => Units.ext (Subtype.ext (by rw [← θ.weight_point,← θ.weight_point,h]))

lemma finite_index : θ.point.range.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff,← θ.point.range.index_comap_of_surjective θ.row_surjective,
    ← Subgroup.finiteIndex_iff]
  apply Idele.finiteIndex
  · apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [θ.box_open.mem_nhds θ.box.one_mem] with x hx
    have : θ.row x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    change θ.row x ∈ θ.point.range
    exact this.symm ▸ θ.point.range.one_mem
  · rintro _ ⟨t,rfl⟩
    exact ⟨t,rfl⟩

def step (v : FinPlace K) : θ.Row :=
  θ.row (Idele.single _ v.uniformizer)

def ideal : θ.Row →* (FracIdeal (↥K))ˣ :=
  QuotientGroup.lift _ Idele.ideal (by
    rw [Idele.ker_ideal]
    intro x hx
    exact Idele.mem_level.mpr fun w _ => (hx w).1)

def N : θ.Row →* ℚ where
  toFun x := absNorm (θ.ideal x).val
  map_one' := by simp
  map_mul' := by simp

lemma N_pos (x) : 0 < θ.N x :=
  lt_of_le_of_ne (absNorm_nonneg _) (Ne.symm ((Group.isUnit x).map θ.N).ne_zero)

lemma N_point (x) : θ.N (θ.point x) = |Algebra.norm ℚ x.val| := by
  change absNorm (Idele.ideal (Idele.diag x)).val = _
  rw [Idele.ideal_diag, coe_toPrincipalIdeal, absNorm_span_singleton]

lemma N_step (v) : θ.N (θ.step v) = (v.resPrime.val : ℚ) ^ v.f := by
  change absNorm (Idele.ideal (Idele.single _ _)).val = _
  rw [Idele.ideal_single, FinPlace.ord_uniformizer, zpow_one, coe_mk0,
    coeIdeal_absNorm, v.absNorm_eq, Nat.cast_pow]

def ord (v : FinPlace K) (x : θ.Row) : ℤ := count (↥K) v (θ.ideal x).val

lemma ord_row (v) (x : Idele K) :
    θ.ord v (θ.row x) = v.ord (x (fin v)) := Idele.count_ideal ..

lemma ord_one (v) : θ.ord v 1 = 0 := by simp [ord,count_one]

lemma ord_mul (v) (x y) : θ.ord v (x*y) = θ.ord v x + θ.ord v y := by
  unfold ord
  rw [map_mul, Units.val_mul, count_mul _ _ (Units.ne_zero _) (Units.ne_zero _)]

lemma norm_rule (x : θ.Row) (hn : ∀ v, 0 ≤ θ.ord v x) :
    ∃ n : ℕ, θ.N x = n ∧
      ∀ p : Nat.Primes, p.val ∣ n ↔ ∃ v, v.resPrime = p ∧ 0 < θ.ord v x := by
  have hf : Set.Finite {v | θ.ord v x ≠ 0} :=
    finite_factors (θ.ideal x).val
  refine ⟨∏ v ∈ hf.toFinset, v.resPrime.val ^ (v.f * (θ.ord v x).toNat), ?_, ?_⟩
  · let a (v : FinPlace K) := (v.asIdeal : FracIdeal (↥K)) ^ θ.ord v x
    have he : ∏ᶠ v, a v = (θ.ideal x).val :=
      finprod_heightOneSpectrum_factorization' _ (Units.ne_zero _)
    have sub : Function.mulSupport a ⊆ ↑hf.toFinset :=
      fun v hv => hf.mem_toFinset.mpr (fun h => hv (by simp [a,h]))
    change absNorm _ = _
    rw [← he, finprod_eq_prod_of_mulSupport_subset _ sub, map_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun v _ => ?_)
    rw [show a v = (v.asIdeal : FracIdeal (↥K)) ^ (θ.ord v x).toNat by
          simp [a,← zpow_natCast, Int.toNat_of_nonneg (hn v)]]
    rw [map_pow, coeIdeal_absNorm, v.absNorm_eq, pow_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
  · intro p
    rw [p.2.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨v,hv,h⟩
      have h0 : θ.ord v x ≠ 0 := hf.mem_toFinset.mp hv
      exact ⟨v, Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 v.resPrime.2).mp
        (p.2.dvd_of_dvd_pow h)).symm, lt_of_le_of_ne (hn v) (Ne.symm h0)⟩
    · rintro ⟨v,rfl,h⟩
      exact ⟨v,hf.mem_toFinset.mpr h.ne',dvd_pow_self _
        (mul_ne_zero v.f_pos.ne' (by omega))⟩

/-- Which rows are active in theta. -/
structure Active (x : θ.Row) : Prop where
  nonneg (v : FinPlace K) : 0 ≤ θ.ord v x
  pinned (v) (hv : ¬ θ.Unram v) : ∀ t : Idele K, θ.row t = x → t (fin v) ∈ θ.factor (fin v)

lemma active_row (t : Idele K) :
    θ.Active (θ.row t) ↔
    (∀ v, 0 ≤ θ.ord v (θ.row t)) ∧
    ∀ v, ¬ θ.Unram v → t (fin v) ∈ θ.factor (fin v) := by
  refine ⟨fun h => ⟨h.nonneg,fun v hv => h.pinned v hv _ rfl⟩,
    fun h => ⟨h.1, fun v hv t' e => ?_⟩⟩
  have he : t' / t ∈ θ.box := QuotientGroup.eq_iff_div_mem.mp e
  rw [← div_mul_cancel (t' (fin v)) (t (fin v))]
  exact (θ.factor _).mul_mem (he _) (h.2 v hv)

lemma active_one : θ.Active 1 := by
  rw [← map_one θ.row, active_row, map_one]
  exact ⟨fun _ => (θ.ord_one _).ge, fun _ _ => (θ.factor _).one_mem⟩

lemma ord_step_self (v) : θ.ord v (θ.step v) = 1 := by
  rw [step,ord_row,Idele.single_same,FinPlace.ord_uniformizer]

lemma ord_step_ne {v w} (hne : v ≠ w) : θ.ord v (θ.step w) = 0 := by
  rw [step,ord_row,Idele.single_ne (by simpa using hne), FinPlace.ord_one]

lemma active_step {v} (hv : θ.Unram v) (x : θ.Row) :
    θ.Active x ↔ θ.Active (θ.step v * x) ∧ 0 < θ.ord v (θ.step v * x) := by
  obtain ⟨t,rfl⟩ := θ.row_surjective x
  rw [ord_mul,ord_step_self,step,← map_mul,active_row,active_row,map_mul,← step]
  simp only [ord_mul]
  have eq (w) (hw : ¬ θ.Unram w) :
      (Idele.single (fin v) v.uniformizer * t) (fin w) = t (fin w) := by
    change Idele.single _ _ _ * _ = _
    have : w ≠ v := by rintro rfl; exact hw hv
    rw [Idele.single_ne (by simpa using this), one_mul]
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨⟨fun w => add_nonneg ?_ (h w), fun w hw => by rw [eq w hw]; exact hp w hw⟩,
      add_pos_of_pos_of_nonneg (by decide) (h v)⟩
    rcases eq_or_ne w v with rfl|ne
    · rw [θ.ord_step_self]; decide
    · rw [θ.ord_step_ne ne]
  · rintro ⟨⟨h,hp⟩,hs⟩
    refine ⟨fun w => ?_, fun w hw => by rw [← eq w hw]; exact hp w hw⟩
    rcases eq_or_ne w v with rfl|ne
    · omega
    · simpa [θ.ord_step_ne ne] using h w

/-- Archimedean local factor is unrestricted (by connectedness). -/
lemma mem_factor_inf (k : Imag K) (v : InfinitePlace K) (x) : x ∈ θ.factor (.inf v) := by
  have := k.complex
  exact Place.Infinity.sign_ker_le v (θ.factor_open _)
    (Place.Infinity.sign_complex ((isTotallyComplex_iff _).mp this _) x)

lemma active_N_one (k : Imag K) (x) (hx : θ.Active x) (hn : θ.N x = 1) : x = 1 := by
  obtain ⟨t,rfl⟩ := θ.row_surjective x
  obtain ⟨n,he,h⟩ := θ.norm_rule _ hx.nonneg
  have : n = 1 := by exact_mod_cast he.symm.trans hn
  subst n
  apply (QuotientGroup.eq_one_iff t).mpr
  intro w
  cases w with
  | inf v => exact θ.mem_factor_inf k v _
  | fin v =>
    by_cases hv : θ.Unram v
    · have hz : θ.ord v (θ.row t) = 0 := le_antisymm
        (not_lt.mp (fun hpos =>
          v.resPrime.2.not_dvd_one ((h _).mpr ⟨v,rfl,hpos⟩))) (hx.nonneg v)
      rw [ord_row, Idele.mem_subgroup_ord] at hz
      exact ⟨hz,hv _ hz⟩
    · exact hx.pinned _ hv t rfl

/-! ### Active condition is locally constant in finite additive coordinates -/

open Classical in
def allowed (v : FinPlace K) : Set (fin v).Completion :=
  if θ.Unram v then (fin v).subring else Units.val '' (θ.factor (fin v))

lemma compactOpen_allowed (v : FinPlace K) :
    IsCompact (θ.allowed v) ∧ IsOpen (θ.allowed v) := by
  unfold allowed
  split
  · exact ⟨isCompact_subring _ (by simp), isOpen_subring _⟩
  · have hc := (θ.factor (fin v)).isClosed_of_isOpen (θ.factor_open _)
    exact ⟨((isCompact_subgroup (fin v) (by simp)).of_isClosed_subset hc
      (fun _ h => h.1)).image Units.continuous_val,
      Units.isOpenEmbedding_val.isOpenMap _ (θ.factor_open _)⟩

lemma mem_allowed (v : FinPlace K) (x : (fin v).Completionˣ) :
    x.val ∈ θ.allowed v ↔
      0 ≤ v.ord x ∧ (¬ θ.Unram v → x ∈ θ.factor (fin v)) := by
  unfold allowed
  split
  · rename_i h
    simp [h,v.ord_nonneg_iff]
  · rename_i h
    rw [Units.val_injective.mem_set_image]
    exact ⟨fun hx => ⟨((Idele.mem_subgroup_ord).mpr hx.1).ge, fun _ => hx⟩, fun hx => hx.2 h⟩

lemma active_iff (x : Idele K) :
    θ.Active (θ.row x) ↔
      ∀ v, (x (fin v)).val ∈ θ.allowed v := by
  simp_rw [active_row, ord_row, mem_allowed, forall_and]

-- Same factorial trick as PadicLogarithms.Gross.Quadratic.Pairs
lemma eventually_periodic (v : FinPlace K) (y : (fin v).Completion) :
    ∀ᶠ n : ℕ in atTop, ∀ x,
      x + n.factorial • y ∈ θ.allowed v ↔ x ∈ θ.allowed v := by
  obtain ⟨hc,ho⟩ := θ.compactOpen_allowed v
  obtain ⟨δ,hδ,h⟩ := hc.exists_cthickening_subset_open ho Set.Subset.rfl
  let p := v.resPrime.val
  have hp : ‖(p : (fin v).Completion)‖ < 1 := by
    rw [← map_natCast (algebraMap (↥K) _),Place.norm_algebraMap]
    exact v.abv_resPrime_lt_one
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const ‖y‖
  rw [zero_mul] at H
  obtain ⟨m,hm⟩ := (H.eventually (gt_mem_nhds hδ)).exists
  filter_upwards [eventually_ge_atTop (p ^ m)] with n hn x
  have hd : dist (x + n.factorial • y) x ≤ δ := by
    obtain ⟨a,e⟩ := Nat.dvd_factorial (pow_pos v.resPrime.2.pos m) hn
    rw [dist_eq_norm,add_sub_cancel_left,e,mul_comm, mul_smul]
    apply (IsUltrametricDist.norm_nsmul_le _ _).trans
    rw [nsmul_eq_mul,Nat.cast_pow,norm_mul,norm_pow]
    exact le_of_lt hm
  exact ⟨fun hx => h (Metric.mem_cthickening_of_dist_le _ _ _ _ hx
    (by rw [dist_comm]; exact hd)), fun hx => h (Metric.mem_cthickening_of_dist_le _ _ _ _ hx hd)⟩

def region (t : Idele K) : Set (↥K) :=
  {x | ∀ v, (t (fin v)).val * algebraMap (↥K) _ x ∈ θ.allowed v}

lemma mem_region (t : Idele K) (x : (↥K)ˣ) :
    x.val ∈ θ.region t ↔ θ.Active (θ.row t * θ.point x) := by
  change _ ↔ θ.Active (θ.row t * θ.row (Idele.diag x))
  rw [← map_mul,active_iff]; rfl

lemma region_periodic (t : Idele K) (y : (↥K)) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ x, x + m • y ∈ θ.region t ↔ x ∈ θ.region t := by
  let a (v : FinPlace K) := (t (fin v)).val * algebraMap (↥K) _ y
  have hf : ∀ᶠ v in cofinite, θ.Unram v ∧ a v ∈ (fin v).subring := by
    let b : Adele K := Idele.toAdele t * algebraMap (↥K) (Adele K) y
    exact θ.almost_unram.and (Place.eventually_iff_fin.mp b.2)
  have he := (eventually_all_finite (eventually_cofinite.mp hf)).mpr
    (fun v _ => θ.eventually_periodic v (a v))
  obtain ⟨n,hn⟩ := he.exists
  refine ⟨n.factorial, by positivity, fun x => forall_congr' fun v => ?_⟩
  rw [natCast_zsmul,map_add,map_nsmul,mul_add,mul_smul_comm]
  by_cases h : θ.Unram v ∧ a v ∈ (fin v).subring
  · rw [allowed, ite_eq_left h.1]
    exact (fin v).subring.add_mem_cancel_right ((fin v).subring.nsmul_mem h.2 _)
  · exact hn v h _

/-! ### Two-term Euler recursion -/

open Classical in
def term (n : ℚ) (x : θ.Row) : ℂ :=
  if θ.Active x ∧ θ.N x = n then (θ.weight x).val else 0

lemma term_nonzero {n x} (h : θ.term n x ≠ 0) : θ.Active x ∧ θ.N x = n := by
  by_contra hh; exact h (ite_eq_right hh)

def a (n : ℚ) : ℂ := ∑' x, θ.term n x

lemma a_one (k : Imag K) : θ.a 1 = 1 := by
  rw [a, tsum_eq_single 1]
  · simp [term,active_one]
  · intro x hx
    by_contra h
    obtain ⟨h1,h2⟩ := θ.term_nonzero h
    exact hx (θ.active_N_one k _ h1 h2)

lemma term_over {q : Nat.Primes} {n : ℕ} {x}
    (h : θ.term (q.val * n) x ≠ 0) : ∃ v, v.resPrime = q ∧ 0 < θ.ord v x := by
  obtain ⟨ha,e⟩ := θ.term_nonzero h
  obtain ⟨m,hm,hv⟩ := θ.norm_rule x ha.nonneg
  have : m = q.val * n := by exact_mod_cast hm.symm.trans e
  exact (hv _).mp (by rw [this]; exact dvd_mul_right ..)

lemma a_frac (q : Nat.Primes) (n : ℕ) :
    θ.a ((n : ℚ)/q.val) = if q.val ∣ n then θ.a (n / q.val : ℕ) else 0 := by
  split
  · rw [Nat.cast_div (by assumption) (by exact_mod_cast q.2.ne_zero)]
  · rename_i hn
    have H (x) : θ.term ((n : ℚ)/q.val) x = 0 := by
      by_contra h
      obtain ⟨ha,e⟩ := θ.term_nonzero h
      obtain ⟨m,hm,-⟩ := θ.norm_rule x ha.nonneg
      have : n = m * q.val := by
        exact_mod_cast (div_eq_iff (by exact_mod_cast q.2.ne_zero)).mp (e.symm.trans hm)
      exact hn (by rw [this]; exact dvd_mul_left ..)
    simp [a,H]

variable (hs : ∀ n, Summable (θ.term n))
include hs

lemma shift_sum (y : θ.Row) (n m : ℚ) (hm : θ.N y * n = m)
    (P : θ.Row → Prop) [DecidablePred P]
    (ha : ∀ x, θ.Active x ↔ θ.Active (y * x) ∧ P (y * x)) :
    HasSum (fun x => if P x then θ.term m x else 0) ((θ.weight y).val * θ.a n) := by
  classical
  apply (Equiv.mulLeft y).hasSum_iff.mp
  apply ((hs n).hasSum.mul_left (θ.weight y).val).congr_fun
  intro x
  rw [Function.comp_apply, Equiv.coe_mulLeft, ← hm]
  simp only [term, map_mul, Units.val_mul, mul_right_inj' (θ.N_pos y).ne', ha x]
  by_cases h : P (y*x) <;> simp [h]

lemma inert (q : Nat.Primes) (v : FinPlace K) (hv : θ.Unram v)
    (cover : ∀ u : FinPlace K, u.resPrime = q → u = v)
    (nev : θ.N (θ.step v) = (q.val : ℚ) ^ 2)
    (n : ℕ) :
    θ.a (q.val * n) = (θ.weight (θ.step v)).val * θ.a ((n : ℚ)/q.val) := by
  apply (hs _).hasSum.unique
  have ne : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  apply (θ.shift_sum hs _ _ (q.val * n) (by rw [nev]; field_simp)
    (fun x => 0 < θ.ord v x) (θ.active_step hv)).congr_fun
  intro x
  split
  · rfl
  · by_contra h
    obtain ⟨u,e,pos⟩ := θ.term_over h
    rw [cover u e] at pos
    contradiction

lemma split_pair (q : Nat.Primes) (v w : FinPlace K) (hne : v ≠ w)
    (hv : θ.Unram v) (hw : θ.Unram w)
    (cover : ∀ u : FinPlace K, u.resPrime = q → u = v ∨ u = w)
    (nev : θ.N (θ.step v) = q.val) (new : θ.N (θ.step w) = q.val)
    (n : ℕ) :
    ((θ.weight (θ.step v)).val + (θ.weight (θ.step w)).val) * θ.a n =
      θ.a (q.val * n) + (θ.weight (θ.step v)).val * (θ.weight (θ.step w)).val *
        θ.a ((n : ℚ)/q.val) := by
  have ne : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  have hv' := θ.shift_sum hs (θ.step v) n (q.val*n) (by rw [nev])
    (fun x => 0 < θ.ord v x) (θ.active_step hv)
  have hw' := θ.shift_sum hs (θ.step w) n (q.val*n) (by rw [new])
    (fun x => 0 < θ.ord w x) (θ.active_step hw)
  have hboth := θ.shift_sum hs (θ.step v * θ.step w) (n / (q.val : ℚ)) (q.val*n)
    (by rw [map_mul,nev,new]; field_simp)
    (fun x => 0 < θ.ord v x ∧ 0 < θ.ord w x)
    (fun x => by
      have hmul : (θ.step v * θ.step w) * x = θ.step v * (θ.step w * x) :=
        @mul_assoc (Idele K ⧸ θ.box) inferInstance (θ.step v) (θ.step w) x
      rw [hmul, θ.active_step hw x, θ.active_step hv, and_assoc,
        θ.ord_mul w (θ.step v), θ.ord_step_ne hne.symm, zero_add])
  rw [add_mul, ← Units.val_mul, ← map_mul]
  refine (hv'.add hw').unique (((hs _).hasSum.add hboth).congr_fun (fun x => ?_))
  by_cases h : θ.term (q.val * n) x = 0
  · simp [h]
  obtain ⟨u,e,pos⟩ := θ.term_over h
  rcases cover u e with rfl|rfl
  · simp [pos]
  · simp [pos, add_comm]

end FormChar
end OAI.NumberTheory.Transcendence.Modularity.CM
