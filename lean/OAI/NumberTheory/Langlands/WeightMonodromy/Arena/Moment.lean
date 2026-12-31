module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Arena.Target

/-!
# High activation

The centered moments induction of P7 tests-interpolation §P.7.
In an auxiliary arena, with the region geometry of `Target`.
Testing in kernels via witnesses replaces the choice of a complementary
multiplier for the induction (as distinct from local length calculations).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Arena

open Analysis.Langlands

open MT Finset Pulse

variable {B : Bank} [B.OK] [FiniteAPI B.geo] [TapAPI B]
variable {m : Model B} {R : Type} [CommRing R]
variable {A : Arena m R} {p : Target}

/-- Drive powers supply the same energy on progressively shorter bands. -/
lemma pow_fuel (hm : A.adm p.marker)
    {w : Signals R} (hw : w ∈ house m R p.drive_sector) (h : w ∈ A.win 0 p.marker)
    (n : ℕ) (hn : 1 ≤ n) :
    w^n ∈ A.win 0 (p.fuel n) := by
  have hf (j) (hj : 1 ≤ j) : A.adm (p.fuel j) :=
    A.smaller hm (p.fuel_frame hj) (.of_forall (p.fuel_le hj))
  have h₁ := A.mono (hf 1 le_rfl) hm (.of_forall (p.fuel_le Nat.one_pos)) h
  induction n, hn using Nat.le_induction with
  | base => rwa [pow_one]
  | succ n hn ih =>
    rw [pow_succ]
    exact A.energy (hf n hn) (hf 1 le_rfl) (hf _ (by omega))
      (p.fuel_charge n) (pow_mem hw n) hw ih h₁

omit [B.OK] [FiniteAPI B.geo] [TapAPI B] in
lemma adm_left (ht : A.adm p.test) (j : ℕ) : A.adm (p.left j) := by
  rw [p.left_eq]
  exact A.adm_indicator ht ((p.tail_sector j).meas.preimage measurable_fst).compl

/-- The left part sees moments centered at the fuel itself. -/
lemma left_good (hm : A.adm p.marker) (ht : A.adm p.test)
    {w : Signals R} (hw : w ∈ house m R p.drive_sector) (h : w ∈ A.win 0 p.marker)
    {L : ℕ → Signals R} {j : ℕ}
    (hL : ∀ i ≤ j, L i ∈ house m R (p.tail_sector i)) :
    center w L j ∈ A.win 0 (p.left j) := by
  have ha := adm_left ht j
  rw [center_eq]
  refine add_mem (sum_mem fun i hi => ?_) ?_
  · rw [mem_range] at hi
    rw [mul_assoc, ← nsmul_eq_mul]
    refine nsmul_mem ?_ _
    have hp : 1 ≤ j-i := by omega
    have hf := A.smaller hm (p.fuel_frame hp) (.of_forall (p.fuel_le hp))
    exact A.energy hf A.admits_zero ha (p.left_charge hi)
      (pow_mem (neg_mem hw) _) (hL i hi.le) (pow_fuel hm (neg_mem hw) (neg_mem h) _ hp)
      (A.house_zero _ (hL i hi.le))
  · have hg := (p.G_pos le_rfl).le
    refine A.tap ha (p.tail_sector j).meas.compl hg (.of_forall fun y => ?_)
      ((show m.TypeOn _ _ from hL j le_rfl) _ hg)
    rw [p.left_eq, patch]
    by_cases hy : y.1 ∈ p.tail j
    · simp [hy]
    simpa [hy] using p.test_le y

lemma test_mul (ht : A.adm p.test) {x : R}
    {u v : Signals R} (hu : u ∈ house m R p.wall_sector)
    (hv : v ∈ house m R p.drive_sector)
    (h : u ∈ A.win x p.test) :
    u*v ∈ A.win x p.test :=
  A.mul p.wall_sector p.drive_sector ht A.admits_zero ht p.test_charge hu hv h
    (A.house_zero _ hv)

/-- Correct from w to the original center. -/
lemma change_center (ht : A.adm p.test) {j : ℕ} {x : R} {L : ℕ → Signals R}
    {M v : Signals R}
    (htype : ∀ i < j, center M L i ∈ house m R p.wall_sector)
    (hv : v ∈ house m R p.drive_sector)
    (ih : ∀ i < j, broadcast (x^(p.k-i)) * center M L i ∈ A.win (x^p.k) p.test) :
    broadcast (x^(p.k-j)) *
      (center (M - broadcast x * v) L j - center M L j) ∈ A.win (x^p.k) p.test := by
  rw [sub_eq_add_neg M, center_shift, center_eq _ (center M L), add_sub_cancel_right, mul_sum]
  refine sum_mem fun i hi => ?_
  rw [mem_range] at hi
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show p.k - i ≤ p.k - j + (j-i) by omega)
  rw [neg_neg, mul_pow]
  have hy : broadcast (x^(p.k-j)) * broadcast x ^ (j-i) =
      broadcast (x^(p.k-i)) * broadcast (x^d) := by
    rw [← map_pow, ← map_mul, ← pow_add, e, pow_add, map_mul]
  have hg : broadcast (x^(p.k-i)) * center M L i *
      ((j.choose i : Signals R) * v^(j-i) * broadcast (x^d)) ∈ A.win (x^p.k) p.test :=
    test_mul ht (mul_mem (broadcast_mem m _ _) (htype i hi))
      (mul_mem (mul_mem (natCast_mem _ _) (pow_mem hv _)) (broadcast_mem m _ _))
      (ih i hi)
  convert hg using 1
  linear_combination (j.choose i : Signals R) * v^(j-i) * center M L i * hy

omit [B.OK] [FiniteAPI B.geo] [TapAPI B] in
lemma test_of_guard {g : ℝ} (hg : 1000*p.D*p.H ≤ g)
    (ht : A.adm p.test) {x : R} {j} {u : Signals R}
    (guard : m.Tap (patch (p.tail j) g) u) (h : u ∈ A.win x (p.left j)) :
    u ∈ A.win x p.test := by
  have hs := (p.tail_sector j).meas
  have hz : MeasurableSet (Prod.fst ⁻¹' p.tail j : Set Square.Xi) := hs.preimage measurable_fst
  rw [p.left_eq] at h
  refine A.patching x ht _ hz ⟨?_, h⟩
  have ha := A.adm_indicator ht hz
  refine A.easier x ha (A.tap ha hs (p.G_pos hg).le (.of_forall fun y => ?_) guard)
  by_cases hy : y.1 ∈ p.tail j
  · simpa [hy,patch] using (p.test_le y).trans hg
  simp [hy,patch]

lemma moment_wall {M : Signals R} (hM : m.TypeOn p.drive M)
    {L : ℕ → Signals R} {j : ℕ} (hL : ∀ i ≤ j, m.TypeOn (p.tail i) (L i)) :
    center M L j ∈ house m R p.wall_sector :=
  sum_mem fun i hi => mul_mem
    (mul_mem (natCast_mem _ _) (pow_mem (neg_mem (house_face p.drive_sector hM)) _))
    (house_face (p.tail_sector i) (hL i (Nat.le_of_lt_succ (mem_range.mp hi))))

theorem high (hm : A.adm p.marker) (ht : A.adm p.test)
    {d : ℕ} (hd : p.k ≤ d) {g : ℝ} (hg : 1000*p.D*p.H ≤ g)
    {M V : Signals R} {L : ℕ → Signals R} {x : R}
    (hM : m.TypeOn p.drive M) (hV : m.TypeOn p.drive V)
    (marker : M ∈ A.win x p.marker)
    (hL : ∀ i ≤ d, m.TypeOn (p.tail i) (L i))
    (guards : ∀ i, 1 ≤ i → i ≤ d → m.Tap (patch (p.tail i) g) (center M L i)) :
    center M L d * V ∈ A.win (x^p.k) p.target := by
  obtain ⟨v,hv,h⟩ := A.witness hm p.drive_sector hM marker
  have hw : M - broadcast x * v ∈ house m R p.drive_sector :=
    sub_mem hM (mul_mem (broadcast_mem m _ _) hv)
  have wall (i) (hi : i ≤ d) : center M L i ∈ house m R p.wall_sector :=
    moment_wall hM fun _ he => hL _ (he.trans hi)
  have core (j) (hj : j ≤ d) :
      broadcast (x^(p.k-j)) * center M L j ∈ A.win (x^p.k) p.test := by
    induction j using Nat.strong_induction_on with | h j ih =>
    by_cases hj₁ : j = 0
    · subst j
      rw [Nat.sub_zero]
      exact A.trivial _ ht _ (habitat_floor p.wall_sector.region (wall _ hj))
    refine test_of_guard hg ht ((guards j (by omega) hj).map (fun a => x^(p.k-j) * a)) ?_
    have ha := adm_left ht j
    have error := change_center ht (j := j) (fun i hi => wall i (by omega))
      hv (x := x) (fun i hi => ih i hi (by omega))
    have good := A.scalar ha (x^(p.k-j)) _ (A.easier (x^p.k) ha
      (left_good hm ht hw h fun _ hi => hL _ (hi.trans hj)))
    simpa only [mul_sub, sub_sub_cancel] using
      sub_mem good (A.mono ha ht (.of_forall (p.left_le j)) error)
  have ha := A.smaller ht p.target_frame (.of_forall p.target_le)
  refine A.mono ha ht (.of_forall p.target_le) (test_mul ht (wall d le_rfl) hV ?_)
  simpa only [Nat.sub_eq_zero_of_le hd, pow_zero, map_one, one_mul] using core d le_rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Arena
