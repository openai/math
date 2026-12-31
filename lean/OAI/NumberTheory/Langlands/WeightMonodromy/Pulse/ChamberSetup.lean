module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Chamber
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Words
import OAI.NumberTheory.Langlands.WeightMonodromy.Cover
import OAI.NumberTheory.Langlands.BallField
import Mathlib.NumberTheory.Bertrand

/-! # Supplying chambers -/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open ArithmeticGeometry.Langlands

open EN MT _root_.NumberField ArithmeticIntersections Real Filter

lemma above (K : GField) (p : Nat.Primes) :
    ∃ v : FinPlace K, v.p = p := by
  have card : 1 < Nat.card (Word K p 1) := by
    rw [word_card,pow_one]
    exact one_lt_pow₀ p.2.one_lt (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have := (Finite.one_lt_card_iff_nontrivial).mp card
  obtain ⟨I,m,g⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (red K p 1))
  have h : (p : 𝓞 K) ∈ I :=
    g (red_eq_zero.mpr (by rw [pow_one]))
  have ne : I ≠ ⊥ := by
    intro e
    rw [e,Ideal.mem_bot, Nat.cast_eq_zero] at h
    exact p.2.pos.ne' h
  let v : FinPlace K := ⟨I,m.isPrime,ne⟩
  exact ⟨v,Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.2 p.2).mp
    ((v.natCast_mem _).mp h))⟩

lemma inv_mem {K : Type} [Field K] (k : Subring K) [Finite k] (a : K) (ha : a ∈ k) :
    a⁻¹ ∈ k := by
  rcases eq_or_ne a 0 with rfl|ne
  · simp
  let g (x : k) : k := ⟨a*x,k.mul_mem ha x.2⟩
  have inj : Function.Injective g := fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ ne (congrArg Subtype.val e))
  obtain ⟨x,h⟩ := (Finite.injective_iff_surjective.mp inj) 1
  have : a * x = 1 := congrArg Subtype.val h
  rw [inv_eq_of_mul_eq_one_right this]
  exact x.2

lemma residue_uniform {K X D : Type} [NormedField K] [IsUltrametricDist K]
    [CommRing D] [Finite D] {p : Nat.Primes}
    (char : CharP (resField K) (p:ℕ))
    (f : D →+* resField K) (g : X → D)
    (y : X × D → K) (h : ∀ a, ‖y a‖ ≤ 1)
    (e : ∀ a, unitBall.residue K ⟨y a,h a⟩ = f (a.2 - g a.1)) :
    ∃ q, (p:ℕ) ≤ q ∧ ResSlot q y := by
  have fin : Finite f.range := Set.finite_coe_iff.mpr (Set.finite_range _)
  let k := f.range.toSubfield (inv_mem f.range)
  have : CharP k (p:ℕ) := by
    rw [CharP.charP_iff_prime_eq_zero p.2]
    apply k.subtype.injective
    rw [map_natCast,map_zero,(char.cast_eq_zero_iff _).mpr dvd_rfl]
  have : Finite k := fin
  have card := Nat.card_le_card_of_injective _ (ZMod.castHom (dvd_refl (p:ℕ)) k).injective
  rw [Nat.card_eq_fintype_card,ZMod.card] at card
  refine ⟨_,card,h,k,fin,rfl,?_,?_⟩
  · intro a
    exact ⟨_,(e a).symm⟩
  · intro a b
    obtain ⟨c,hc⟩ := (b-a).property
    change f c = (b:resField K) - (a:resField K) at hc
    apply Nat.card_congr
    refine Equiv.subtypeEquiv ((Equiv.refl _).prodCongr (Equiv.addRight c)) ?_
    rintro ⟨x,d⟩
    let r (u) := unitBall.residue K ⟨y u,h u⟩
    change r (x,d) = a ↔ r (x,d+c) = b
    unfold r
    rw [e,e]
    change f (d-g x) = _ ↔ f (d+c-g x) = _
    rw [show d+c-g x = d-g x + c by abel,map_add,hc,
      ← add_sub_assoc,add_comm,sub_eq_iff_eq_add,add_right_inj]

lemma residue_slot (R : Request) (v : FinPlace R.M.P) (n : ℕ+)
    (r : R.F n → 𝓞 R.K) (hr : Function.RightInverse r (OKMod.mk R.K n))
    (dvd : (v.p:ℕ) ∣ (n:ℕ)) :
    ∃ q, (v.p:ℕ) ≤ q ∧ ResSlot q (R.M.emb v ∘ R.obs r) := by
  let τ := ((R.M.emb v).comp R.f).comp R.g.toRingHom
  have char : CharP (resField (Cp v.p)) (v.p:ℕ) := by
    rw [CharP.charP_iff_prime_eq_zero v.p.2,
      ← map_natCast (unitBall.residue (Cp v.p)),unitBall.residue_eq_zero]
    change ‖(v.p : Cp v.p)‖ < 1
    rw [← map_natCast (algebraMap ℚ_[v.p.val] (Cp v.p)), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.2.one_lt)
  let f := (unitBall.residue _).comp (integerMap τ)
  let g := OKMod.lift R.K n f ((char.cast_eq_zero_iff _).mpr dvd)
  refine residue_uniform char g (X := R.X) (R.pick n) _ (fun a =>
    norm_integer_le_one τ (R.diff r a)) ?_
  intro a
  change f (R.diff r a) = g _
  have mk : OKMod.mk R.K n (R.diff r a) = a.2 - R.pick n a.1 :=
    (map_sub ..).trans (congrArg₂ (· - ·) (hr _) rfl)
  rw [← mk]
  rfl

/-- A modulus covering all local widths, together with a witness
place already of wide residue characteristic. -/
lemma request_modulus (R : Request) (big : 4 ≤ R.M.R) :
    ∃ (v : FinPlace R.M.P) (n : ℕ+),
      R.u ≤ log (v.p:ℕ) ∧ (v.p:ℕ) ∣ (n:ℕ) ∧
      log (n:ℕ) ≤ 4*(log R.M.R + R.u) ∧
      ∀ i : Option R.M.ι, ∃ k : ℕ, 0 < k ∧
        R.u ≤ k * log ((R.M.site i).p:ℕ) ∧ (((R.M.site i).p:ℕ)^k ∣ (n:ℕ)) := by
  have hu : 0 < R.u := sub_pos.mpr R.ab
  have hr : 0 ≤ log R.M.R := log_nonneg (by linarith)
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈exp R.u⌉₊ (by positivity)
  obtain ⟨v,hv⟩ := above R.M.P ⟨p,hp⟩
  have ev : (v.p:ℕ) = p := congrArg Subtype.val hv
  let P (i) := ((R.M.site i).p:ℕ)
  have pos (i) : 1 < P i := (R.M.site i).p.2.one_lt
  have pos' (i) : (0:ℝ) < P i := by exact_mod_cast Nat.zero_lt_of_lt (pos i)
  have s (i) : (P i : ℝ) ≤ R.M.R := by cases i; exact R.M.anchor_le; exact R.M.target_le _
  have lp (i) : 0 < log (P i) := log_pos (by exact_mod_cast pos i)
  let k := fun i => ⌈R.u / log (P i)⌉₊
  have hp0 := hp.pos

  let n := ∏ i, P i ^ k i
  have hn : 0 < n := Finset.prod_pos (fun i _ => pow_pos (Nat.zero_lt_of_lt (pos i)) _)
  refine ⟨v,⟨p*n,mul_pos hp0 hn⟩,?_,?_,?_,?_⟩
  · rw [ev,← exp_le_exp,exp_log (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast lo.le)
  · rw [ev]
    exact dvd_mul_right _ _
  · have small : (p:ℝ) ≤ R.M.R * exp R.u :=
      (show (p:ℝ) ≤ 2*⌈exp R.u⌉₊ by exact_mod_cast hi).trans
        (by nlinarith [Nat.ceil_lt_add_one (exp_pos R.u).le,one_le_exp hu.le])
    have logp := log_le_log (by positivity) small
    rw [log_mul (by linarith) (by positivity),log_exp] at logp
    have sum : log n ≤ 3 * (log R.M.R + R.u) := by
      simp only [n,Nat.cast_prod,Nat.cast_pow]
      rw [Real.log_prod (fun i _ => pow_ne_zero _ (pos' i).ne')]
      refine (Finset.sum_le_card_nsmul _ _ (log R.M.R + R.u) (fun i _ => ?_)).trans ?_
      · rw [log_pow]
        have h : (k i:ℝ)-1 < R.u / log (P i) :=
          sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_nonneg hu.le (lp i).le))
        rw [lt_div_iff₀ (lp i)] at h
        linarith only [h,log_le_log (pos' i) (s i)]
      · rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_option]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.add_le_add_right R.M.card 1) (by positivity)

    change log ((p*n:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr hp0.ne') (Nat.cast_ne_zero.mpr hn.ne')]
    linarith only [sum,logp]
  · intro i
    exact ⟨k i,Nat.ceil_pos.mpr (div_pos hu (lp i)),
      (div_le_iff₀ (lp i)).mp (Nat.le_ceil _),
      dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun i => P i ^ k i) (Finset.mem_univ i)) p⟩

lemma quantity {R : Request} {n c : ℝ} (bn : 0 < n)
    (small : log n ≤ 4 * (log R.M.R + R.u)) (bc : 1 ≤ c)
    (big : c ≤ R.M.R) (big' : 1 ≤ log R.M.R) :
    0 ≤ R.size ∧ n * (c * rootDiscr R.K) + exp R.w ≤ exp R.size := by
  have rd : 1 ≤ rootDiscr R.K := by
    rw [rootDiscr_def]
    apply Real.one_le_rpow _ (by positivity)
    have h : 1 ≤ |discr R.K| := by have := abs_pos.mpr (discr_ne_zero R.K); omega
    exact_mod_cast h
  have d := log_nonneg rd
  have u : 0 < R.u := sub_pos.mpr R.ab
  have h : R.w ≤ R.size - 1 := by unfold Request.size; linarith
  refine ⟨by linarith [R.hw], ?_⟩
  have e : n * (c * rootDiscr R.K) ≤ exp (R.size-1) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul bn.ne' (by positivity),
      log_mul (by positivity) (by positivity)]
    unfold Request.size
    linarith [log_le_log (by positivity) big,R.hw]
  calc
    _ ≤ exp (R.size-1) * 2 := by linarith only [e,exp_le_exp.mpr h]
    _ ≤ exp (R.size-1) * exp 1 := by
      gcongr
      linarith [Real.add_one_le_exp 1]
    _ = exp R.size := by rw [← exp_add,sub_add_cancel]

public theorem chambers : ∀ᶠ s in atTop, ∀ R : Request, R.M.R = s → Nonempty (Chamber R) := by
  obtain ⟨c,hc,cover⟩ := exists_okmod_cover

  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop c,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with s hs big big'
  rintro R rfl
  obtain ⟨v,n,wide,dvd,small,rich⟩ := request_modulus R hs
  choose r hr house using cover R.K n
  have ⟨size,bound⟩ := quantity (by exact_mod_cast n.pos) small hc big big'
  obtain ⟨q,hq,fresh⟩ := residue_slot R v n r hr dvd
  have int (y) : IsIntegral ℤ (R.obs r y) :=
    (R.diff r y).property.map (R.f.comp R.g.toRingHom).toIntAlgHom
  have ok (σ : R.M.P →+* ℂ) (y) : ‖σ (R.obs r y)‖ ≤ exp R.size := by
    have sm := (SmallAt.sub (house y.2) (R.fits y.1))
    exact (sm ((σ.comp R.f).comp R.g.toRingHom)).trans bound
  obtain ⟨disk⟩ := R.M.paid.disk (R.Y n) _ size int ok v fresh
  refine ⟨⟨n,r,hr,?_,?_,q,wide.trans ?_,disk⟩⟩
  · intro i
    obtain ⟨k,_,h⟩ := rich i
    exact ⟨k,h⟩
  · intro i
    obtain ⟨k,h,_,d⟩ := rich i
    exact residue_slot _ _ _ _ hr ((dvd_pow_self _ h.ne').trans d)
  · exact log_le_log (by exact_mod_cast v.p.2.pos) (by exact_mod_cast hq)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
