module

public import OAI.NumberTheory.ShaAV.Seed.Trap.API
public import OAI.NumberTheory.ShaAV.Seed.Trap.Different
public import OAI.NumberTheory.ShaAV.Seed.Trap.Sharp

/-!
# Reducing local trapping to analytic conditions on the target sections

We ask for transversality and quantitative separation with robustness under
small perturbation, and that pointwise norms of target sections be comparable
to probes as in `diff_bound`. We show this suffices for the arithmetic conclusion
on the local different. Indeed, apply `diff_bound` to the difference from the center
of any root of the perturbed tuple. By separation, no other root is too near,
in particular no other local conjugate. Also on a suitable annulus the perturbed
section tuple takes moderately large values. Thus, when the sup norm perturbation
is sufficiently small, the unperturbed tuple and corresponding probes separate
our root from that annulus.
-/

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable (X : AV) {F : Amb} {d : X.Defined F} (T : Twist (X.auto d)) (n : ℕ)
  (V : Amb) {p : Nat.Primes} (e : Pad p)

@[expose] public section

/-- Measure chord using the differences to a center. -/
def centered (w : World) (c x y : X) : ℝ :=
  X.chord w (c-x) (c-y)

/-- Section norm comparable to a multilinear probe on points computed from the
difference to a center. -/
def Comparable (w : World) (c : X) (K : Amb) (s : ℝ) (g : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (m : I → ℕ) (b : I → X)
    (a : (I → X.ι) → ℂ),
    (∀ j, X.Rat K (b j)) ∧ (∀ i, a i ∈ K) ∧ (∀ i, w.v (a i) ≤ 1) ∧
    ∀ x, s * probe X w m b a (c-x) ≤ X.fee n 1 w g x ∧
      X.fee n 1 w g x ≤ probe X w m b a (c-x)

/-- Separation estimate in our notation. -/
abbrev Sep (w : World) (c : X) (s : ℝ) (f : Fin X.g → X → ℂ) : Prop :=
  Separates w.v (X.meter n 1 w) (centered X w c) s f

/-- Analytic conditions on the target tuple. -/
structure Prepared (s : ℝ) (h : Fin X.g → X → ℂ) : Prop where
  sections : ∀ j, h j ∈ X.sec n 1 ∧ Covariant T.actAll (V ⊔ padQ e) (h j) ∧
    ∀ x, X.fee n 1 (.fin e) (h j) x ≤ 1
  probe : ∀ j, Comparable X n (.fin e) (T.ctr e) (V ⊔ ur e) s (h j)
  stable : ∀ f : Fin X.g → X → ℂ, (∀ j, f j ∈ X.sec n 1) →
    (∀ j x, X.fee n 1 (.fin e) (f j - h j) x ≤ s) →
      X.Transverse (n ^ 2 * 1) (fun j => X.geo n 1 (f j)) ∧
      Sep X n (.fin e) (T.ctr e) s f

/-- Supply of prepared tuples, with uniform constants. -/
def PreparedExists : Prop :=
  ∀ (X : AV) [X.Standard] [X.Algebraic] {F : Amb} [NumberField F] (d : X.Defined F),
    ∃ (C : ℕ) (s : ℝ), 0 < s ∧ s < 1 ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ T : Twist (X.auto d), T.Killed n →
      ∀ V : Amb, F ≤ V →
      ∀ p, ResidueWide V p (n ^ C) →
      ∀ e : Pad p, ∃ h, Prepared X T n V e s h

end

variable {X T n V e} {w : World} {c u v : X} {s : ℝ} {f h : Fin X.g → X → ℂ}

private theorem sep_at (sep : Sep X n w c s f) (hu : u ∈ zeros f) (hs : 0 < s)
    (hpos : 0 < centered X w c u v) (hnear : centered X w c u v ≤ s) :
    ∃ j, s * centered X w c u v ≤ X.fee n 1 w (f j) v := by
  obtain ⟨j, hj⟩ := sep u v hpos hnear
  rw [hu j, map_zero, zero_mul] at hj
  exact ⟨j, (le_max_iff.mp hj).resolve_left (mul_pos hs hpos).not_ge⟩

private theorem unique (sep : Sep X n w c s f) (hu : u ∈ zeros f) (hs : 0 < s)
    (hv : v ∈ zeros f) (hnear : centered X w c u v ≤ s) : v = u := by
  by_contra hne
  have pos : 0 < centered X w c u v :=
    (X.chord_pos _).mpr (by simpa using Ne.symm hne)
  obtain ⟨j, hj⟩ := sep_at sep hu hs pos hnear
  rw [AV.fee, hv j, map_zero, zero_mul] at hj
  exact (mul_pos hs pos).not_ge hj

private theorem fix [NumberField F] (sep : Sep X n (.fin e) (T.ctr e) s f)
    (hu : u ∈ zeros f) (hs : 0 < s) (sm : T.Smooth u) (hV : F ≤ V)
    (cov : ∀ j, Covariant T.actAll V (f j))
    (g) (hi : g ∈ inertia e) (hg : Fixes g V)
    (hnear : X.chord (.fin e) (T.ctr e - u) (X.act g (T.ctr e - u)) ≤ s) :
    Fixes g (T.field V u) := by
  let i : fixer F := ⟨g, hg.mono hV⟩
  refine (sm.fixes_field_iff i).mpr ⟨hg, unique sep hu hs ?_ ?_⟩
  · intro j
    rw [← T.actAll_val, cov j i.val hg, hu j, map_zero]
  · have eq := T.sub_act i (T.ctr e) u
    rw [T.defined_ctr e i (Fixes.mono hi le_sup_left)] at eq
    rw [centered, eq]
    exact hnear

private theorem distinguish [MetricKit] [X.Standard] [X.Algebraic] [Mist.Ultra w.v]
    (sep : Sep X n w c s f) (hu : u ∈ zeros f) (hs : 0 < s) (hs' : s < 1)
    (probe : ∀ j, Comparable X n w c V s (h j))
    (near : ∀ j x, X.fee n 1 w (f j - h j) x ≤ s^4)
    (y : X) (h₁ : s^2 < X.chord w (c-u) y) (h₂ : X.chord w (c-u) y ≤ s) :
    Distinguish X w V (s^3) (c-u) y := by
  obtain ⟨v, rfl⟩ : ∃ v, y = c-v := ⟨c-y, by simp⟩
  change s^2 < centered X w c u v at h₁
  obtain ⟨j, hj⟩ := sep_at sep hu hs ((sq_nonneg s).trans_lt h₁) h₂
  obtain ⟨I, _, _, m, b, a, hb, ha, ha', cmp⟩ := probe j
  have near' x : w.v (f j x - h j x) * X.meter n 1 w x ≤ s^4 := near j x
  refine ⟨I, inferInstance, inferInstance, m, b, a, hb, ha, ha', ?_, ?_⟩
  · have small := near' u
    rw [hu j] at small
    mist only [hs, small, (cmp u).1] unfold [AV.fee]
  · mist only [hs, hs', h₁, hj, near' v, X.meter_pos n 1 w v, (cmp v).2] unfold [AV.fee]

public theorem of_prepared [MetricKit] (input : PreparedExists) : Theory where
  trap X _ F _ d := by
    have := d.algebraic
    obtain ⟨B, s, hs, hs', prepare⟩ := input X d
    obtain ⟨D, bound⟩ := diff_bound X d (pow_pos hs 3)
      (by mist) (show s^2 < s by mist) hs'.le
    let C := max B ⌈D⌉₊
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (pow_pos hs 4)
      (show (2:ℝ)⁻¹ < 1 by norm_num)
    refine ⟨C, r, fun n hn T ht V _ hV p hp e => ?_⟩
    have le : n^B ≤ n^C := Nat.pow_le_pow_right (by omega) (le_max_left ..)
    obtain ⟨h, prep⟩ := prepare n hn T ht V hV p (hp.mono le_rfl le) e
    refine ⟨h, prep.sections, fun f mem cov near => ?_⟩
    have near' j x : X.fee n 1 (.fin e) (f j - h j) x ≤ s^4 := by
      refine (near j x).trans (le_trans ?_ hr.le)
      have : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
      gcongr
    obtain ⟨trans, sep⟩ := prep.stable f mem (fun j x => (near' j x).trans (by mist only [hs, hs']))
    refine ⟨trans, fun u hu sm _ => ?_⟩
    have dc : D ≤ C := (Nat.le_ceil D).trans (Nat.cast_le.mpr (le_max_right ..))
    refine (bound V (T.field V u) hV (T.le_field ..) p e (T.ctr e - u) ?_
      (fix sep hu hs sm hV cov)
      (distinguish sep hu hs hs' prep.probe near')).trans (by gcongr)
    exact (X.auto_defined_of_le d ((T.base_le_field ..).trans le_sup_left)).mp
      (((T.defined_ctr e).mono
        ((show padQ e ≤ ur e from le_sup_left).trans le_sup_right)).sub_twist
          ((sm.defined_field V).mono le_sup_left))

end SAV.Trap
