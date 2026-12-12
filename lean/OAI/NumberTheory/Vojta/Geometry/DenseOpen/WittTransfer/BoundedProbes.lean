module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.PolynomialBoxes
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.FrobeniusProbes

/-!
# Extraction from bounded probes

Pass probes through the polynomial ring, apply them to powers of the
given polynomial. On each chart, the given polynomial satisfies a box
bound; this transfers via peeling to the probe images, giving a uniform
chart bound even as the power varies.

In particular the extraction is from a single family of probes that
works for all the charts. We don't require the probes to *commute* with
substitutions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth

open Filter MvPolynomial

variable {σ : Type} [Fintype σ]
variable {k : Type} [Field k] {U : UltraDatum k}
variable {G : Type} [Field G] [Algebra k G]
variable {J : Type}

def InPB (E : ExtensionDatum U G) (m : ℕ) (t : J → G)
    (N : Matrix σ σ G) (n : ℕ) (p : InternalPolynomial σ U.u E.G') : Prop :=
  ∀ᶠ i in U.u, p.rep i ∈
    pb (U.k' i) (E.red i ∘ t) (N.map (E.red i)) ^ (n * q U m i)

variable {E : ExtensionDatum U G} {m : ℕ}
variable {t : J → G} {N M : Matrix σ σ G} {n : ℕ} {p : InternalPolynomial σ U.u E.G'}

theorem Rep.inPB {ps} (h : Rep p ps) :
    InPB E m t N n p ↔
      ∀ᶠ i in U.u, ps i ∈
        pb (U.k' i) (E.red i ∘ t) (N.map (E.red i)) ^ (n * q U m i) := by
  apply eventually_congr
  filter_upwards [h.eq (Rep.rep _)] with i hi
  rw [hi]

theorem InPB.pow (h : InPB E m t N n p) (d : ℕ) :
    InPB E m t N (d*n) (p^d) := by
  apply ((Rep.rep p).pow d).inPB.mpr
  filter_upwards [h] with i hi
  rw [mul_assoc, mul_comm d, pow_mul]
  exact Submodule.pow_mem_pow _ hi d

theorem InPB.mono (h : InPB E m t N n p) {n'} (hn : n ≤ n') :
    InPB E m t N n' p := by
  filter_upwards [h] with i hi
  exact pow_le_pow_right' (one_le_pb (k := U.k' i) (E.red i ∘ t) (N.map (E.red i)))
    (Nat.mul_le_mul_right _ hn) hi

theorem InPB.deg (h : InPB E m t N n p) :
    DegLe (q U m) p n := by
  filter_upwards [h] with i hi using deg_of_mem_pb hi

theorem rep_gen (E : ExtensionDatum U G) (t : J → G) (N : Matrix σ σ G) (a) :
    Rep (standard σ E.incl (generators t N a))
      (fun i => generators (E.red i ∘ t) (N.map (E.red i)) a) := by
  rcases a with _|(j|a)
  · simp only [generators, map_one]
    exact Rep.one
  · exact (rep_red E (t j)).standard_C σ
  · simp only [generators, linSub_X, map_sum, map_mul, Matrix.map_apply]
    exact Rep.sum _ fun b _ =>
      ((rep_red E (N a b)).standard_C σ).mul (rep_standard_X E.incl b)

local notation "Q" => q U m
local notation "B" => bd σ U.u E.G' Q
local notation "τ" => polyMap σ (twist E.incl m) Q

theorem peel_internal [Fintype J] (hn : Fintype.card (Option (J ⊕ σ)) ≤ n)
    {x : B} (hx : InPB E m t N (n+1) x.val) :
    ∃ y : Option (J ⊕ σ) → B, (∀ a, InPB E m t N n (y a).val) ∧
      x = ∑ a, τ (generators t N a) * y a := by
  have h : ∀ᶠ i in U.u, ∃ y : Option (J ⊕ σ) → MvPolynomial σ (E.G' i),
      (∀ a, y a ∈ pb (U.k' i) (E.red i ∘ t) (N.map (E.red i)) ^ (n * Q i)) ∧
      x.val.rep i = ∑ a, generators (E.red i ∘ t) (N.map (E.red i)) a ^ Q i * y a := by
    filter_upwards [hx] with i hi
    rw [add_comm n, add_mul, one_mul] at hi
    apply peel _ hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by simpa using q_pos U m i)
  obtain ⟨ys, hys⟩ := Filter.skolem.mp h
  have hy (a) : InPB E m t N n (Ultrafield.mk (fun i => ys i a)) := by
    apply (Rep.mk _).inPB.mpr
    filter_upwards [hys] with i hi using hi.1 a
  refine ⟨fun a => ⟨_, n, (hy a).deg⟩, hy, ?_⟩
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  have hsum := Rep.sum Finset.univ fun a _ =>
    ((rep_gen E t N a).polyMap_twist m).mul (Rep.mk (fun i => ys i a))
  exact ((Rep.rep _).eq_iff hsum).mpr (hys.mono fun i hi => hi.2)

variable {P : Probes (twist E.incl m)}
local notation "PP" => P.poly σ (q_pos U m)

theorem probe_fixed [Finite J] (hP : Bounded E m P)
    (t : J → G) (N M : Matrix σ σ G) (n : ℕ) :
    ∃ W : Submodule k G, W.FG ∧ ∀ ψ ∈ (PP).maps, ∀ x : B,
      InPB E m t N n x.val → linSub M (ψ x) ∈ coeffsIn σ W := by
  obtain ⟨s, hs⟩ :=
    ((Set.finite_range t).union (Set.finite_range (Function.uncurry N))).exists_finset_coe
  obtain ⟨V, hV, h⟩ := hP s n
  obtain ⟨W, hW, hw⟩ := fg_linSub M n hV
  refine ⟨W, hW, fun ψ hψ x hx => hw _ (Probes.poly_deg hψ hx.deg) ?_⟩
  rw [mem_coeffsIn]
  intro d
  obtain ⟨φ, hφ, c, hc⟩ := Probes.poly_coeff hψ x d
  rw [hc]
  apply h φ hφ
  apply ((Rep.rep x.val).ic c).inBox.mpr
  filter_upwards [hx] with i hi
  refine mem_coeffsIn.mp (pb_pow_le_coeffsIn (E.box s i) ?_ ?_ ?_ _ hi) _
  · exact Submodule.one_le.mp (E.one_le_box _ _)
  · intro j
    apply E.red_mem_box
    exact hs.ge <| Or.inl ⟨j, rfl⟩
  · intro a b
    apply E.red_mem_box
    exact hs.ge <| Or.inr ⟨⟨a, b⟩, rfl⟩

variable [DecidableEq σ]

theorem probe_all [Fintype J] (hP : Bounded E m P)
    (A : Subalgebra k G) (ht : ∀ j, t j ∈ A) (hNM : N * M = 1) :
    ∃ s : Finset G, ∀ ψ ∈ (PP).maps, ∀ n, ∀ x : B,
      InPB E m t N n x.val →
        linSub M (ψ x) ∈ coeffsIn σ (Submodule.span A (s : Set G)) := by
  let r := Fintype.card (Option (J ⊕ σ))
  obtain ⟨_, ⟨s, rfl⟩, h⟩ := probe_fixed hP t N M r
  refine ⟨s, fun ψ hψ n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    by_cases hn : n ≤ r
    · exact mem_coeffsIn.mpr fun d => Submodule.span_le_restrictScalars k A _
        (mem_coeffsIn.mp (h ψ hψ x (hx.mono hn)) d)
    · cases n with
      | zero => exact (hn (Nat.zero_le _)).elim
      | succ n =>
        have hr : r ≤ n := by omega
        obtain ⟨y, hy, rfl⟩ := peel_internal hr hx
        rw [map_sum, map_sum]
        apply Submodule.sum_mem
        intro a _
        rw [(PP).linear ψ hψ, map_mul]
        exact gen_mul_mem hNM A ht _ (ih n (Nat.lt_succ_self _) _ (hy a)) a

theorem red_matrix_rel (E : ExtensionDatum U G) (h : M * N = 1) :
    ∀ᶠ i in U.u, M.map (E.red i) * N.map (E.red i) = 1 := by
  simp_rw [← Matrix.ext_iff, eventually_all]
  intro a b
  have h1 : Rep (E.incl ((M * N) a b))
      (fun i => (M.map (E.red i) * N.map (E.red i)) a b) := by
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
    exact Rep.sum _ fun c _ => (rep_red E (M a c)).mul (rep_red E (N c b))
  have h2 : Rep (E.incl ((1 : Matrix σ σ G) a b)) (fun i => (1 : Matrix σ σ (E.G' i)) a b) := by
    by_cases he : a = b
    · simpa only [Matrix.one_apply, ite_eq_left he, map_one] using
        (Rep.one (u := U.u) (S := E.G'))
    · simpa only [Matrix.one_apply, ite_eq_right he, map_zero] using
        (Rep.zero (u := U.u) (S := E.G'))
  exact (h1.eq_iff h2).mp (by rw [h])

theorem chart (hP : Bounded E m P) (A : Subalgebra k G) (h : G)
    (hM : IsUnit M) (x : B)
    {R : ∀ i, MvPolynomial σ (E.G' i)} (hx : Rep x.val R)
    (hc : E.CostAll A Q (fun i => Set.range (fun b =>
      E.red i h ^ Q i * coeff b (linSub (M.map (E.red i)) (R i))))) :
    ∃ s : Finset G, ∀ n : ℕ, ∀ ψ ∈ (PP).maps, ∀ b,
      h ^ n * coeff b (linSub M (ψ (x^n))) ∈ Submodule.span A (s : Set G) := by
  obtain ⟨d, hd⟩ := x.property
  obtain ⟨s, hs, c, hc⟩ := hc
  let t : s → G := (↑)
  let N : Matrix σ σ G := ↑(hM.unit⁻¹)
  have hMN : M * N = 1 := hM.unit.val_inv
  have hNM : N * M = 1 := hM.unit.inv_val
  have hb : InPB E m t N (c+d) (τ (C h) * x).val := by
    rw [Subring.coe_mul]
    apply ((((rep_red E h).twisted m).polyMap_C σ).mul hx).inPB.mpr
    filter_upwards [red_matrix_rel E hMN, hc, hx.degLe.mp hd] with i hi hci hdi
    let y := C (E.red i h ^ Q i) * linSub (M.map (E.red i)) (R i)
    have he : linSub (N.map (E.red i)) y = C (E.red i h ^ Q i) * R i := by
      dsimp [y]
      rw [map_mul, linSub_C, ← AlgHom.comp_apply, ← linSub_mul, hi, linSub_one]
      rfl
    rw [add_mul, ← he]
    apply linSub_mem_pb
    · intro b
      have he' : Set.range (E.red i ∘ t) = E.red i '' (s : Set G) := by
        rw [Set.range_comp]
        simp [t]
      rw [he']
      exact hci _ ⟨b, (coeff_C_mul ..).symm⟩
    · refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_linSub_le ..).trans hdi
  obtain ⟨s', hs'⟩ := probe_all hP A (t := t) (fun j => hs j.property) hNM
  refine ⟨s', fun n ψ hψ b => ?_⟩
  have hb' : InPB E m t N (n*(c+d)) ((τ (C h) * x)^n).val := by
    rw [Subring.coe_pow]
    exact hb.pow n
  have hmem := mem_coeffsIn.mp (hs' ψ hψ _ _ hb') b
  rw [mul_pow, ← map_pow (τ), ← map_pow C, (PP).linear ψ hψ, map_mul, linSub_C,
    coeff_C_mul] at hmem
  exact hmem

theorem extraction (hprobes : HasProbes E) : E.GoodExtraction := by
  intro σ _ _ J A h M hM m N R _ hR hc
  obtain ⟨P, hP⟩ := hprobes m
  obtain ⟨hne, hd⟩ := eventually_and.mp hR
  let x : bd σ U.u E.G' (q U m) := ⟨Ultrafield.mk R, N, (Rep.mk R).degLe.mpr hd⟩
  have hx : Rep x.val R := Rep.mk R
  choose s hs using fun j => chart hP (A j) (h j) (hM j) x hx (hc j)
  refine ⟨s, fun n => ?_⟩
  have hx' : Rep (x^n).val (fun i => R i ^ n) := by
    rw [Subring.coe_pow]
    exact hx.pow n
  have hn : x^n ≠ 0 := by
    have : (x^n).val ≠ 0 :=
      (hx'.ne_iff Rep.zero).mpr (hne.mono fun _ hi => pow_ne_zero _ hi)
    exact fun h => this (by rw [h]; rfl)
  obtain ⟨ψ, hψ, hψx⟩ := (P.poly σ (q_pos U m)).sep hn
  refine ⟨ψ (x^n), hψx, Probes.poly_deg hψ ?_, fun j => hs j n ψ hψ⟩
  apply hx'.degLe.mpr
  filter_upwards [hd] with i hi
  rw [mul_assoc]
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hi)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
