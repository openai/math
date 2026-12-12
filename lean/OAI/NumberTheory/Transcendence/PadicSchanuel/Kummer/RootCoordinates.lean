module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer.BoundedRelations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer.PoweredLocus
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ApproximationData
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Approximation
import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.SplitMeans
import OAI.NumberTheory.Transcendence.Schanuel.Places.Height
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Root coordinates for Kummer shifts

Over a family of approximation points, the ultrafilter allows one common set
of pivot coordinates. Bounded multiplicative and additive relations determine
the remaining coordinates. A Galois shift changes the selected roots in
increments given by the quantitative Kummer bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer

open Filter OAI.NumberTheory.Transcendence.Schanuel

variable {p n : ℕ} [Fact p.Prime] {z : Fin n → ℂ_[p]}
variable (s : Source z) (e : ProductFormula.PadicAlgEquiv p)

/-- The approximation point transported to the complex numbers. -/
def Source.base (i : ℕ) : Coord n → ℂ := e.symm ∘ s.family.w i

/-- The transported approximation point after powering. -/
def Source.center (j i : ℕ) : Coord n → ℂ := power (p ^ j) (s.base e i)

lemma Source.center_eq (j i) :
    s.center e j i = e.symm ∘ power (p ^ j) (s.family.w i) :=
  (power_map ..).symm

lemma Source.base_ne (i l) : s.base e i l ≠ 0 :=
  (map_ne_zero e.symm).mpr (s.w_ne i l)

lemma Source.center_ne (j i l) : s.center e j i l ≠ 0 := by
  rw [s.center_eq]
  exact (map_ne_zero e.symm).mpr (s.power_ne j i l)

open MvPolynomial in
lemma Source.center_locus (j : ℕ) (P : MvPolynomial (Coord n) ℤ) : ∀ᶠ i in s.c.U,
    aeval (s.center e j i) P = 0 ↔ aeval (exponentialCoordinates (scale j z)) P = 0 := by
  filter_upwards [s.locus_power j P] with i hi
  let φ := e.symm.toAlgHom.restrictScalars ℤ
  rw [← hi, ← map_eq_zero φ, ← AlgHom.comp_apply, comp_aeval, s.center_eq]
  rfl

lemma Source.base_varies : ∃ l, ∀ i, Transcendental ℚ (s.base e i (.inl l)) := by
  obtain ⟨l, hl⟩ := s.varies
  refine ⟨l, fun i h => hl i ?_⟩
  simpa [Source.base] using h.algHom e.toAlgHom

lemma Source.center_varies (j : ℕ) : ∃ l, ∀ i, Transcendental ℚ (s.center e j i (.inl l)) := by
  obtain ⟨l, hl⟩ := s.base_varies e
  exact ⟨l, fun i => (hl i).pow (pow_pos (Fact.out : p.Prime).pos _)⟩

/-- Compatible data for Kummer shifts along an approximation family. -/
structure RootShiftData (tc : ℂ) (L : ℕ) where
  J : Finset (Fin n)
  m : ℕ → ℕ
  r : ℕ → J → ℂ_[p]
  ζ : ℕ → ℂ
  u : ℕ → ℕ
  u_pos (i) : 0 < u i
  m_large (i) : s.c.k i ^ s.c.a ≤ (L : ℝ) ^ m i
  m_le (i) : (L : ℝ) ^ m i ≤ (L : ℝ) * s.c.k i ^ s.c.a
  ζ_prim (i) : IsPrimitiveRoot (ζ i) (L ^ m i)
  r_pow (i l) : r i l ^ (L ^ m i) = s.family.w i (.inl l)
  r_near (i l) : ‖r i l - 1‖ < 1
  B : ℕ → ℕ
  small : s.c.Sub (fun i => (B i : ℝ))
  chart : ∀ᶠ i in s.c.U, Chart (s.base e i) (s.base e i ∘ Sum.inl) tc L (u i) (B i) J

variable {tc : ℂ} {L : ℕ}

lemma Source.sub_cost (q L C D : ℕ) :
    s.c.Sub (fun i => (cost q n L C D (s.family.H i) : ℝ)) := by
  unfold cost
  push_cast
  apply GrowthScale.Rate.pow_sub
  apply GrowthScale.Rate.mul_const
  apply GrowthScale.Rate.pow_sub
  apply GrowthScale.Rate.pow_sub
  exact ((s.c.sub_const _).add s.size).add ((s.size.pow_sub q).mul_const _)

lemma exists_rootShiftData (sep : Orbit.Separation)
    (ht : IsAlgebraic ℚ tc) (hL : L.Prime) (hLp : L ≠ p) :
    Nonempty (RootShiftData s e tc L) := by
  obtain ⟨l, hl⟩ := s.base_varies e
  obtain ⟨C, D, h⟩ := exists_chart sep _
    (s.family.indep.map e.symm.toAlgHom.injective.injOn)
    ht (Sum.inl : Fin n → Coord n) hL
  choose u J hJ using fun i => h (s.family.H i) (s.base e i)
    ((s.family.sheet i).sizedRoot e.symm) (fun _ => s.base_ne e _ _) ⟨l, hl i⟩
  obtain ⟨J', hJ'⟩ : ∃ J', ∀ᶠ i in s.c.U, J i = J' := by
    simp_rw [← Ultrafilter.frequently_iff_eventually]
    exact frequently_exists.mp (Eventually.frequently (Eventually.of_forall fun _ => ⟨_, rfl⟩))
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL.one_lt
  choose m hm using fun i => exists_nat_pow_near
    (Real.one_le_rpow (s.c.one_lt_k i).le s.c.a_pos.le) hLr
  choose r hr using fun i l => s.root_near hL hLp (m i + 1) i l
  choose ζ hζ using fun i =>
    have : NeZero (L ^ (m i + 1)) := ⟨pow_ne_zero _ hL.ne_zero⟩
    HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (L ^ (m i + 1))
  exact ⟨{
    J := J'
    m i := m i + 1
    r i l := r i l
    ζ := ζ
    u := u
    u_pos i := (hJ i).pos
    m_large i := (hm i).2.le
    m_le i := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (hm i).1 (by positivity)
    ζ_prim := hζ
    r_pow i _ := (hr i _).1
    r_near i _ := (hr i _).2
    B i := cost (Fintype.card (Coord n)) n L C D (s.family.H i)
    small := s.sub_cost _ _ _ _
    chart := hJ'.mono fun i he => he ▸ hJ i
  }⟩

namespace RootShiftData
variable {s e} (d : RootShiftData s e tc L)

lemma card_pos : 0 < d.J.card :=
  let ⟨_, hi⟩ := d.chart.exists
  Finset.card_pos.mpr hi.nonempty

lemma u_small : s.c.Sub (fun i => (d.u i : ℝ)) :=
  d.small.of_le (d.chart.mono fun _ h => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr h.le⟩)

/-- Bounded pivot relations for polynomial contact. -/
lemma rows (j : ℕ) : ∀ᶠ i in s.c.U,
    ∀ l ∉ d.J, ∃ r : Fin n → ℤ, (∀ q, ‖r q‖ ≤ d.B i) ∧ r l ≠ 0 ∧
      (∀ q ∉ d.J, q ≠ l → r q = 0) ∧
      ∏ q, s.center e j i (.inl q) ^ r q = 1 ∧
      ∑ q, r q * (s.center e j i (.inr q) - 1) = 0 := by
  filter_upwards [d.chart, s.additive _ d.small] with i h ha l hl
  obtain ⟨r, hr, hl', hd, hprod⟩ := h.row l hl
  have hb (q) : ‖r q‖ ≤ d.B i := by
    rw [Int.norm_eq_abs]
    simpa using (Nat.cast_le (α := ℝ)).mpr (hr q)
  refine ⟨r, hb, hl', hd, ?_, ?_⟩
  · have comm (x : ℂ) (t : ℤ) : (x ^ (p ^ j)) ^ t = (x ^ t) ^ (p ^ j) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    simp only [Source.center, power_inl, comm, Finset.prod_pow]
    simp only [Function.comp_apply] at hprod
    rw [hprod, one_pow]
  · have hprod' : ∏ q, s.family.w i (.inl q) ^ r q = 1 := by
      simpa [Source.base] using congrArg e hprod
    apply e.injective
    rw [s.center_eq]
    simp only [Function.comp_apply, map_sum, map_mul, map_intCast, map_sub,
      AlgEquiv.apply_symm_apply, power_inr, map_one, add_sub_cancel_left, map_zero]
    simp_rw [mul_left_comm _ ((p ^ j : ℕ) : ℂ_[p])]
    rw [← Finset.mul_sum, ha r hb hprod', mul_zero]

/-- A prescribed root shift at the p-adic embedding of the approximation point. -/
lemma shift : ∀ᶠ i in s.c.U, ∀ α : d.J → ℕ,
    ∃ g : Gal(ℂ_[p]/ℚ),
      (∀ l, g (s.family.w i l) = s.family.w i l) ∧ g (e tc) = e tc ∧
      g (e (d.ζ i)) = e (d.ζ i) ∧
      ∀ l, g (d.r i l) = d.r i l * e (d.ζ i) ^ (d.u i * α l) := by
  filter_upwards [d.chart] with i hi α
  obtain ⟨σ, hw, ht, hζ, hr⟩ := hi.shift _ (d.ζ_prim i).pow_eq_one
    (e.symm ∘ d.r i)
    (fun l => by rw [Function.comp_apply, ← map_pow, d.r_pow]; rfl)
    α
  refine ⟨(e.symm.trans σ).trans e, fun l => ?_, ?_, ?_, fun l => ?_⟩
  · change e (σ (s.base e i l)) = _
    rw [hw, Source.base, Function.comp_apply, e.apply_symm_apply]
  · simp [ht]
  · simp [hζ]
  · change e (σ ((e.symm ∘ d.r i) l)) = _
    rw [hr, map_mul, map_pow, Function.comp_apply, e.apply_symm_apply]

/-- Conditions on embeddings before powering. -/
def zone (i : ℕ) (α : d.J → ℕ) : Set (ProductFormula.PadicAlgEquiv p) :=
  {σ | σ tc = e tc ∧
    (∀ l, dist (σ (s.base e i l)) (exponentialCoordinates z l) ≤ Real.exp (-s.c.k i)) ∧
    ∀ l, ‖σ (e.symm (d.r i l)) / σ (d.ζ i) ^ (d.u i * α l) - 1‖ < 1}

/-- Mass required from the split product-formula law. -/
structure Receipt (μ : ℕ → ProductFormula.Law p) : Prop where
  height (l) : s.c.Sub (fun i => (μ i).h (s.base e i l))
  mass : ∀ᶠ i in s.c.U, ∀ α, s.c.k i ^ (1000 * s.c.a - 1) ≤ (μ i).mass (d.zone i α)

private lemma linear_height (ν : Places.Law) (N : ℕ) (x : ℂ) :
    ν.h (1 + N * (x - 1)) ≤ N * (Real.log 2 + (Real.log 2 + ν.h x)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    rw [add_mul, one_mul, ← add_assoc, add_mul, one_mul]
    refine (ν.h_add ..).trans ?_
    rw [add_left_comm]
    apply add_le_add ih
    apply add_le_add le_rfl
    simpa [sub_eq_add_neg] using ν.h_add x (-1)

variable {d} {μ : ℕ → ProductFormula.Law p}

private lemma Receipt.center_height (ρ : d.Receipt μ) (j : ℕ) (l) :
    s.c.Sub (fun i => (μ i).h (s.center e j i l)) := by
  cases l with
  | inl l =>
    refine ((ρ.height (.inl l)).const_mul ((p ^ j : ℕ) : ℝ)).congr ?_
    exact Eventually.of_forall fun i => ((μ i).toLaw.h_pow ..).symm
  | inr l =>
    have h := s.c.sub_const (Real.log 2)
    refine ((h.add (h.add (ρ.height (.inr l)))).const_mul ((p ^ j : ℕ) : ℝ)).of_le ?_
    exact Eventually.of_forall fun i => ⟨(μ i).toLaw.h_nonneg _, linear_height ..⟩

/-- Construct the approximation data after powering the selected roots,
folding the fixed power into the stride as well. -/
theorem Receipt.packet (ρ : d.Receipt μ) (j : ℕ) :
    ∃ P : Packet s.c (scale j z) (e tc) tc L,
      P.h = d.J.card ∧ P.b = s.center e j ∧ P.μ = μ := by
  let f := d.J.equivFin.symm
  let N := p ^ j
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨{
    h := d.J.card
    sel := fun l => f l
    b := s.center e j
    μ := μ
    u := fun i => N * d.u i
    m := d.m
    ζ := d.ζ
    r := fun i l => e.symm (d.r i (f l)) ^ N
    h_pos := d.card_pos
    sel_inj := Subtype.val_injective.comp f.injective
    b_ne := s.center_ne e j
    b_height := ρ.center_height j
    u_pos := fun i => mul_pos hN (d.u_pos i)
    u_small := ?_
    m_large := d.m_large
    m_le := d.m_le
    ζ_prim := d.ζ_prim
    r_pow := ?_
    hits := ?_
  }, rfl, rfl, rfl⟩
  · simp only [Nat.cast_mul]
    exact d.u_small.const_mul _
  · intro i l
    rw [pow_right_comm, ← map_pow, d.r_pow]
    exact (power_inl N (s.base e i) (f l)).symm
  · filter_upwards [ρ.mass] with i hi α
    refine (hi (α ∘ f.symm)).trans ((μ i).mass_mono ?_)
    rintro σ ⟨ht, hb, hr⟩
    refine ⟨ht, fun l => ?_, fun l => ?_⟩
    · change dist ((σ ∘ power _ _) l) _ ≤ _
      rw [power_map]
      exact close_power s.hz j (Real.exp_pos _).le (s.tiny i) hb l
    · specialize hr (f l)
      rw [Function.comp_apply, f.symm_apply_apply] at hr
      change ‖σ (_ ^ N) / σ (d.ζ i) ^ (N * d.u i * α l) - 1‖ < 1
      rw [map_pow, mul_assoc, mul_comm N, pow_mul, ← div_pow]
      exact PadicComplex.LogTheory.close_pow le_rfl hr N

end RootShiftData
end OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer
