module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.Packet
public import OAI.NumberTheory.Transcendence.Schanuel.Counterexample
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Single-scale packets from sheets

Given a counterexample, invoke sheets (on the coordinates), stations
(on the logarithms), and the product-formula service. Choose the
parameters and a recurrent pivot set. This gives a sequence of
single-scale datasets (`ScalePacket`). We keep the distinguished moving
coordinate equal to its original value.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Approximation

open PolynomialGap Orbit Places Filter

variable {ι : Type} {K : IntermediateField ℚ ℂ}

local notation "τ" => 2 * (Real.pi : ℂ) * Complex.I

@[expose] public section

abbrev Pivots (J : Finset ι) := Option (↥J)

/-- One scale's data towards building a ApproxData.
`c` controls sizes and will eventually tend to zero.
-/
structure ScalePacket (good : Law → Prop) (y z : Option ι → K) (i₀ : Option ι)
    (J : Finset ι) (η c : ℝ) where
  k : ℕ
  large : 2 ≤ k
  d : ℕ
  depth : (k : ℝ)^η ≤ 2^d ∧ 2^d ≤ (k : ℝ)^(2*η)
  p : ℕ
  pos : 0 < p
  W : Matrix (Option ι) (Pivots J) ℤ
  pivot (j) : W (col J j) j = p
  offdiag {j j'} : j ≠ j' → W (col J j) j' = 0
  p_size : (p : ℝ) ≤ (k : ℝ)^c
  W_size (i j) : |(W i j : ℝ)| ≤ (k : ℝ)^c

  μ : Law
  approved : good μ
  event : (Pivots J → ℤ) → Set Arch
  mass (u) : (k : ℝ)^(2*η-1) ≤ μ.mass (event u)
  center : 1 ∈ event 0
  fixes {u σ} : σ ∈ event u → σ Complex.I = Complex.I

  sample : K → ℂ
  moves : sample (y i₀) = y i₀
  height : ∀ a ∈ Set.range y ∪ Set.range z, μ.h (sample a) ≤ (k : ℝ)^c
  close {u σ} : σ ∈ event u → ∀ a ∈ Set.range y ∪ Set.range z,
    dist (σ (sample a)) a ≤ Real.exp (-((k : ℝ)^(1+2*η)))
  rel (i) : (p : ℂ) * sample (z i) = ∑ j, (W i j : ℂ) * sample (z (col J j))

  L : Arch → Option ι → ℂ
  period {u σ} : σ ∈ event u → L σ none = τ
  exp {u σ} : σ ∈ event u → ∀ i, Complex.exp (L σ i) = σ (sample (y i))
  L_close {u σ} : σ ∈ event u → ∀ i,
    dist (L σ i) (z i) ≤ Real.exp (-((k : ℝ)^(1+η)))
  linear {u σ} : σ ∈ event u → ∀ i,
    (p : ℂ) * L σ i = ∑ j, (W i j : ℂ) * L σ (col J j)
  shoot {u σ} : σ ∈ event u → ∀ i,
    σ (Complex.exp ((L 1 i + τ * (W.mulVec u i : ℂ)) / 2^d)) =
      Complex.exp (L σ i / 2^d)

end

private lemma fixed {d : ℕ} (hd : 2 ≤ d) (σ : Arch) (m : ℤ)
    (h : σ (Complex.exp ((τ + τ * (4*m)) / 2^d)) = Complex.exp (τ / 2^d)) :
    σ Complex.I = Complex.I := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  have raise (x : ℂ) : Complex.exp (x / 2^(2+e)) ^ (2^e : ℕ) = Complex.exp (x / 4) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  have H : σ (Complex.exp ((τ + τ * (4*m))/4)) = Complex.exp (τ/4) := by
    rw [← raise, ← raise, map_pow, h]
  have eq : Complex.exp (τ / 4) = Complex.I := by
    rw [show τ / 4 = (Real.pi:ℂ) / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  rw [add_div, Complex.exp_add, show τ * (4*m)/4 = m * τ by ring, Complex.exp_int_mul,
    Complex.exp_two_pi_mul_I, one_zpow, mul_one, eq] at H
  exact H

section

variable {good : Law → Prop} {y z : Option ι → K} {i₀ : Option ι} {η c : ℝ}
variable {t : Type} [Fintype t] {x : t → ℂ} {m : ℕ} {idx : Fin m → t}

private theorem produce_day (S : Family x idx) (ℓ : K → t)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (hit : ℓ (y i₀) ∈ Set.range idx)
    {n R d : ℕ} (s : SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) n R)
    (μ : Law) (approved : good μ)
    (mass : ∀ u, (S.k n : ℝ)^(2*η-1) ≤ μ.mass (packet s d u))
    (height : ∀ i, μ.h (S.w n (x ∘ idx) i) ≤ (S.k n : ℝ)^c)
    (size : 4 * (R : ℝ) ≤ (S.k n : ℝ)^c)
    (depth : (S.k n : ℝ)^η ≤ 2^d ∧ 2^d ≤ (S.k n : ℝ)^(2*η))
    (hd : 2 ≤ d) (margin : 2*η ≤ S.ξ) :
    ∃ P : ScalePacket good y z i₀ s.J η c, P.k = S.k n := by
  have hk : (1:ℝ) ≤ S.k n := by exact_mod_cast one_le_two.trans (S.k_large n)
  have cball := Metric.mem_ball_self (x := x ∘ idx) (S.sheet n).radius
  refine ⟨{
    k := S.k n
    large := S.k_large n
    d := d
    depth := depth
    p := 4*s.p
    pos := mul_pos (by decide) s.pos
    W := (4:ℤ) • s.W
    pivot := fun j => by simp [s.pivot]
    offdiag := fun h => by simp [s.offdiag h]
    p_size := by
      push_cast
      exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.bound) (by norm_num)) size
    W_size := fun i j => by
      apply le_trans _ size
      rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      gcongr
      simpa using (Nat.cast_le (α := ℝ)).mpr (s.height i j)
    μ := μ
    approved := approved
    event := fun u => packet s d ((4:ℤ) • u)
    mass := fun _ => mass _
    center := by rw [smul_zero]; exact one_mem_packet s d
    fixes := fun {u σ} h => by
      have q := h.2.2 none
      rw [s.period cball, s.period h.1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_ofNat] at q
      exact fixed hd σ _ q
    sample := fun a => S.w n (x ∘ idx) (ℓ a)
    moves := by
      rw [← slot _ (.inl ⟨i₀, rfl⟩)]
      obtain ⟨j,hj⟩ := hit
      rw [← hj]
      exact congrFun ((S.sheet n).base _ cball) j
    height := fun a _ => height (ℓ a)
    close := fun h a ha => by
      rw [h.2.1, ← slot a ha]
      refine (dist_le_pi_dist ..).trans (((S.sheet n).close _ h.1).trans ?_)
      gcongr
    rel := fun i => by
      push_cast
      rw [← Function.comp_apply (f := ℓ), mul_assoc, s.algebraic cball i, Finset.mul_sum]
      simp [mul_assoc]
    L := fun σ => s.L (σ ∘ x ∘ idx)
    period := fun h => s.period h.1
    exp := fun h i => by rw [s.exponential h.1, h.2.1]; rfl
    L_close := fun h i => by
      rw [← slot _ (.inr ⟨i, rfl⟩)]
      apply (s.close h.1 i).trans
      gcongr
      linarith
    linear := fun h i => by
      push_cast
      rw [mul_assoc, s.logs h.1, Finset.mul_sum]
      simp [mul_assoc]
    shoot := fun h i => by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul]
      exact h.2.2 i
  }, rfl⟩

private lemma find_depth (k : ℝ) (η : ℝ) (hk : 0 < k) (ha : 2 ≤ k^η) :
    ∃ d : ℕ, 2 ≤ d ∧ k^η ≤ 2^d ∧ 2^d ≤ k^(2*η) := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near (one_le_two.trans ha) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+1, ?_, hhi.le, ?_⟩
  · cases n with
    | succ _ => omega
    | zero => simpa using (not_lt_of_ge ha) (by simpa using hhi)
  · rw [pow_succ, two_mul, Real.rpow_add hk]
    exact mul_le_mul hlo ha (by norm_num) (by positivity)

private lemma packet_margin {C d : ℕ} {k H ξ : ℝ}
    (hk : 1 ≤ k) (hp : 0 < H)
    (hm : 3*η + 2*η*C ≤ ξ)
    (hs : (2*H)^C ≤ k^η) (hd : 2^d ≤ k^(2*η)) :
    k^(2*η-1) ≤ k^(-(1-ξ)) / (2*H*2^d)^C := by
  have hk' := one_pos.trans_le hk
  rw [le_div_iff₀ (by positivity), mul_pow (2*H)]
  calc
    _ ≤ k^(2*η-1) * (k^η * (k^(2*η))^C) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hk'.le, ← Real.rpow_add hk', ← Real.rpow_add hk']
      apply Real.rpow_le_rpow_of_exponent_le hk
      linarith

private lemma cheap (S : Family x idx) (C : ℕ) (u : ℝ) (hc : 0 < c) :
    ∀ᶠ n in atTop, u * (2 * (S.H n : ℝ))^C ≤ (S.k n : ℝ)^c := by
  let a := c / (C + 1)
  have ha : 0 < a := by unfold a; positivity
  have eq : a + a*C = c := by unfold a; field_simp; ring
  filter_upwards [S.subpower a ha,
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp S.scales)).eventually
      (eventually_ge_atTop (u * 2^C))] with n h h'
  have hp : (0:ℝ) < S.k n := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide) (S.k_large n))
  rw [mul_pow, ← mul_assoc, ← eq, Real.rpow_add hp, Real.rpow_mul_natCast hp.le]
  exact mul_le_mul h' (pow_le_pow_left₀ (by positivity) h C) (by positivity) (by positivity)

variable [Fintype ι]

private lemma choose_margin (C : ℕ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, 3*η + 2*η*C ≤ ξ ∧ 2*η ≤ ξ := by
  let η := ξ / (3 + 2*C)
  have := hξ.1
  have p : 0 < η := by unfold η; positivity
  have eq : η * (3 + 2*C) = ξ := div_mul_cancel₀ _ (by positivity)
  have : 0 ≤ η * C := by positivity
  exact ⟨η, ⟨p, by linarith [hξ.2]⟩, by linarith, by linarith⟩

private theorem many_days [SheetOrbits] [PacketBound]
    (adv : Counterexample y z K.val.toRingHom)
    (hg : Adjustable good)
    (S : Family x idx) (ℓ : K → t)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (hit : ℓ (y i₀) ∈ Set.range idx) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, ∀ (c : ℝ), 0 < c → ∀ N : ℕ,
      ∃ (J : Finset ι) (P : ScalePacket good y z i₀ J η c), N ≤ P.k := by
  obtain ⟨C, -, serve⟩ := PacketBound.has hg S (ℓ ∘ z) (ℓ ∘ y)
  obtain ⟨A, ha⟩ := SheetOrbits.has S (ℓ ∘ z) (ℓ ∘ y)
    ((slot _ (.inr ⟨none, rfl⟩)).trans adv.tau) (by
      intro i
      rw [Function.comp_apply, Function.comp_apply, slot _ (.inr ⟨i,rfl⟩),
          slot _ (.inl ⟨i,rfl⟩)]
      exact adv.exp i)
  obtain ⟨η, hη, hm, margin⟩ := choose_margin C S.hξ
  refine ⟨η, hη, fun c hc N => ?_⟩
  apply (eventually_const (f := (atTop : Filter ℕ))).mp
  filter_upwards [ha, cheap S A 4 hc, cheap S C 1 hη.1, cheap S C 1 hc,
    S.scales.eventually (eventually_ge_atTop N),
    ((tendsto_rpow_atTop hη.1).comp (tendsto_natCast_atTop_atTop.comp S.scales)).eventually
      (eventually_ge_atTop 2)] with n hs size h₁ h₂ large high
  rw [one_mul] at h₁ h₂
  obtain ⟨s⟩ := hs
  have hk : (1:ℝ) ≤ S.k n := by exact_mod_cast one_le_two.trans (S.k_large n)
  have hH : (0:ℝ) < S.H n := by exact_mod_cast (show 0 < S.H n from S.hH n)
  obtain ⟨d, hd, depth⟩ := find_depth _ η (one_pos.trans_le hk) high
  obtain ⟨μ, approve, ht, mass⟩ := serve n s d
  obtain ⟨P, eq⟩ := produce_day S ℓ slot hit s μ approve
    (fun u => (packet_margin hk hH hm h₁ depth.2).trans (mass u))
    (fun i => (ht i).trans h₂) (by push_cast; exact size) depth hd margin
  exact ⟨_, P, eq.symm ▸ large⟩

end

@[expose] public section

/-- Run of Days, with a constant set of pivots. -/
structure PacketSequence (good : Law → Prop) (y z : Option ι → K) (i₀ : Option ι) where
  J : Finset ι
  η : ℝ
  margin : η ∈ Set.Ioo (0:ℝ) 1
  c : ℕ → ℝ
  cheap : Tendsto c atTop (nhds 0)
  day (n : ℕ) : ScalePacket good y z i₀ J η (c n)
  grows (n : ℕ) : n ≤ (day n).k

end

public theorem calendar [Sheets] [SheetOrbits] [PacketBound] {good : Law → Prop} (hg : Adjustable good)
    [Fintype ι] {y z : Option ι → K} (adv : Counterexample y z K.val.toRingHom)
    (i₀ : Option ι) (ht : Transcendental ℚ (y i₀ : ℂ)) :
    Nonempty (PacketSequence good y z i₀) := by
  classical
  let t := Set.range y ∪ Set.range z
  let := ((Set.finite_range y).union (Set.finite_range z)).fintype
  let x : t → ℂ := fun a => (a.val : ℂ)
  let ℓ (a : K) : t := if h : a ∈ t then ⟨a,h⟩ else ⟨_,.inl ⟨i₀,rfl⟩⟩
  have slot : ∀ a ∈ t, x (ℓ a) = (a : ℂ) := by intro a ha; simp [x, ℓ, ha]
  obtain ⟨m, idx, hit, S⟩ := Sheets.has x (ℓ (y i₀)) (by rw [slot _ (.inl ⟨_,rfl⟩)]; exact ht)
  obtain ⟨S⟩ := S
  obtain ⟨η, hη, run⟩ := many_days adv hg S ℓ slot hit
  let e (r : ℕ) := 1 / ((r : ℝ) + 1)
  choose slots witness using fun r => run (e r) (by unfold e; positivity) r
  obtain ⟨J, inf⟩ := Finite.exists_infinite_fiber slots
  choose g hgJ hg using (Set.infinite_coe_iff.mp inf).exists_gt
  have exists_day (n : ℕ) : ∃ P : ScalePacket good y z i₀ J η (e (g n)), n ≤ P.k := by
    rw [← (show slots (g n) = J from hgJ n)]
    obtain ⟨P,hP⟩ := witness (g n)
    exact ⟨P,(hg n).le.trans hP⟩
  choose day grows using exists_day
  exact ⟨⟨J, η, hη, e ∘ g,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop_mono (fun n => (hg n).le) tendsto_id),
    day, grows⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Approximation
