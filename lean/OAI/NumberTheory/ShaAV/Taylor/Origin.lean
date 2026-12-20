module

public import OAI.NumberTheory.ShaAV.Taylor.Frame

/-!
# The degree-power surjectivity criterion at the origin

Repackage origin `GoodJet` in the integral packet algebra, in the form
"degree-`k` evaluations fill the packet". This is our input to transport
by dyadic balancing. We also give the other input to simultaneous
interpolation, namely the low-cost homogeneous separators.
-/

public section
namespace SAV.Packet.Frame

open OAI.NumberTheory.RankCircuits.EC
open MvPolynomial

variable [NNData] {q : Nat.Primes} {X : AV} {e : OAI.NumberTheory.ShaFiniteness.Pad q} [Good X e]

section Origin

variable [X.Algebraic]

private theorem monomial_mem (a : Frame X e)
    (ha : a.arc.aff a.i = (X.param.arc 0).coord)
    {n m : ℕ} (hn : n ≤ m * X.e) (d : Fin X.g →₀ ℕ) :
    Taylor.monomial d 1 ∈ a.span n ^ (m + X.jetSlack) := by
  obtain ⟨F, -, hF⟩ := AV.Algebraic.exists_defined (X := X)
  have hi (j d) : ‖e (MvPowerSeries.coeff d ((X.param.arc 0).coord j))‖ ≤ 1 := by
    rw [← ha]
    exact Good.integ a j d
  obtain ⟨P, hP, hc, he⟩ := Good.jet e e hi F hF m d
  obtain ⟨Q, hQ, hmap⟩ := lift_poly (e := e) hP (fun i ↦ (hc i).2)
  rw [span, mem_span_power]
  refine ⟨Q, hQ, Taylor.map_injective (ball e).subtype_injective ?_⟩
  rw [a.map_aeval_coords, hmap, ha, Taylor.map_monomial, map_one]
  refine Taylor.ext fun t ht ↦ ?_
  rw [Taylor.coeff_cut ht, he t (ht.trans hn), Taylor.coeff_monomial ht]

variable (X e) [MetricKit] [X.Standard]

theorem exists_span_top {n m : ℕ} (hn : n ≤ m * X.e) :
    ∃ a : Frame X e, a.span n ^ (m + X.jetSlack) = ⊤ := by
  have hs : X.size (.fin e) 0 = 1 := by
    simpa using (X.weight_eq (w := .fin e) Good.slack 0).symm
  let a : Frame X e := ⟨0, X.lead 0, by rw [PV.Peak, hs, X.coord_lead, map_one]⟩
  have ha : a.arc.aff a.i = (X.param.arc 0).coord := by
    have h := funext (X.param.arc 0).aff_lead
    rw [X.param.arc_base] at h
    simpa [arc, a] using h
  refine ⟨a, top_unique fun x _ ↦ ?_⟩
  rw [← Taylor.sum_monomial_eq x]
  refine Submodule.sum_mem _ (fun d _ ↦ ?_)
  have h := Submodule.smul_mem _ (Taylor.coeff d.val x) (monomial_mem a ha hn d.val)
  rwa [← map_smul, smul_eq_mul, mul_one] at h

end Origin

theorem sep (a b : Frame X e) (n t : ℕ) (h : 1 ≤ X.chord (.fin e) a.z b.z) :
    Sep (ball e) (a.coords n) (b.coords t) (t + 1) := by
  -- Pick a wedge coordinate peaking on the pair.
  have : Nonempty X.ι := ⟨a.i⟩
  obtain ⟨⟨i, j⟩, hij⟩ := (World.fin e).exists_eq_sup fun p : X.ι × X.ι ↦
    X.aff a.z a.i p.1 * X.aff b.z b.i p.2 - X.aff a.z a.i p.2 * X.aff b.z b.i p.1
  have hu : IsUnit (a.val i * b.val j - a.val j * b.val i) := by
    apply ball_unit
    have hw : (World.fin e).v
        (X.aff a.z a.i i * X.aff b.z b.i j - X.aff a.z a.i j * X.aff b.z b.i i) =
        (World.fin e).wedge (X.aff a.z a.i) (X.aff b.z b.i) := hij
    change 1 ≤ (World.fin e).v ((a.val i : ℂ) * b.val j - (a.val j : ℂ) * b.val i)
    simpa only [coe_val, hw, X.wedge_aff,
      a.peak.sup_aff, b.peak.sup_aff, mul_one] using h
  -- Associated hyperplane through b. Raise to the packet nilpotence exponent.
  let L := MvPolynomial.X i * C (b.val j) - MvPolynomial.X j * C (b.val i)
  have hL : L.IsHomogeneous 1 :=
    ((isHomogeneous_X _ _).mul (isHomogeneous_C _ _)).sub
      ((isHomogeneous_X _ _).mul (isHomogeneous_C _ _))
  have h0 (c : Frame X e) (k : ℕ) : Taylor.constantCoeff (aeval (c.coords k) L) =
      c.val i * b.val j - c.val j * b.val i := by
    rw [comp_aeval_apply, funext (c.constantCoeff_coords k), aeval_eq_eval]
    simp [L]
  refine ⟨L ^ (t + 1), by simpa only [one_mul] using hL.pow (t + 1), ?_, ?_⟩
  · rw [map_pow, Taylor.isUnit_iff_constantCoeff, map_pow, h0]
    exact hu.pow _
  · rw [map_pow]
    exact Taylor.pow_eq_zero X.wt_pos (by rw [h0, mul_comm, sub_self]) (Nat.lt_succ_self _)

end SAV.Packet.Frame
