module

public import OAI.NumberTheory.ShaFiniteness.Jets.Divisor

/-!
# Section divisors

The theta calculus supplies factorization and the metric. We track the
divisor through this factorization, reading the multiplicities as
analytic orders and identifying them in the norm product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Filter Topology Divisor

structure Realizes (E : Geo) (d : ℤ) (z : Z) (f : Z → ℂ) (D : Divisor) : Prop where
  sec : E.T.Sec d z f
  effective : 0 ≤ D
  deg : degree D = d
  abel : abelSum D = -pr z
  order (x : Z) : meromorphicOrderAt (E.T.trace d z f x) 0 = (D (pr x) : WithTop ℤ)
  norm (w : World) : ∃ c : ℝ, 0 < c ∧ ∀ x, f x ≠ 0 →
    w.v (f x) / E.weight w d z x = c * green E w D (pr x)

namespace Realizes

variable {E : Geo} {d d' : ℤ} {z z' : Z} {f g : Z → ℂ} {D D' : Divisor}

lemma adjust (h : Realizes E d z f D) (hd : d = d') (hz : z = z') :
    Realizes E d' z' f D := hd ▸ hz ▸ h

lemma order_zero_iff (hf : E.T.Sec d z f) (x) :
    meromorphicOrderAt (E.T.trace d z f x) 0 = 0 ↔ f x ≠ 0 := by
  have ht : Tendsto (E.T.trace d z f x) (𝓝[≠] 0) (𝓝 (f x)) := by
    simpa using (hf.hol x).ana.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [← tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hf.hol x).ana.meromorphicAt]
  exact ⟨fun ⟨_,hne,h⟩ => (tendsto_nhds_unique h ht) ▸ hne, fun h => ⟨_,h,ht⟩⟩

lemma ne_iff (h : Realizes E d z f D) (x) : f x ≠ 0 ↔ D (pr x) = 0 := by
  rw [← order_zero_iff h.sec, h.order, ← WithTop.coe_zero, WithTop.coe_eq_coe]

lemma ne (h : Realizes E d z f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨P,hP⟩ := D.generic_zero.exists
  exact (h.ne_iff P.up).mpr (by simpa) rfl

lemma mul (h : Realizes E d z f D) (k : Realizes E d' z' g D') :
    Realizes E (d+d') (z+z') (fun x => f x * g x) (D + D') where
  sec := h.sec.mul k.sec
  effective := add_nonneg h.effective k.effective
  deg := by rw [map_add, h.deg, k.deg]
  abel := by rw [map_add, h.abel, k.abel, map_add]; abel
  order x := by
    rw [Theta.trace_mul, Finsupp.add_apply, WithTop.coe_add, ← h.order, ← k.order]
    exact meromorphicOrderAt_mul (h.sec.hol x).ana.meromorphicAt (k.sec.hol x).ana.meromorphicAt
  norm w := by
    obtain ⟨a,ha,ea⟩ := h.norm w
    obtain ⟨b,hb,eb⟩ := k.norm w
    refine ⟨_, mul_pos ha hb, ?_⟩
    intro x he
    rw [map_mul, E.weight_add, ← div_mul_div_comm,
      ea _ (left_ne_zero_of_mul he), eb _ (right_ne_zero_of_mul he), green_add]
    ring


lemma degree_zero (hf : E.T.Sec 0 z f) (ne : f ≠ 0) :
    Realizes E 0 z f 0 := by
  have hz : pr z = 0 := by
    by_contra h
    exact ne (funext (hf.zero_of_nonperiod h))
  have h0 : f 0 ≠ 0 := by
    intro h
    apply ne; funext x; rw [hf.phase_of_zero x, h]; simp
  refine ⟨hf, le_rfl, map_zero _, by simp [hz], ?_, ?_⟩
  · intro x
    rw [Finsupp.zero_apply, WithTop.coe_zero, order_zero_iff hf, hf.phase_of_zero x]
    simp [h0]
  · intro w
    refine ⟨_, w.v.pos h0, ?_⟩
    intro x _
    rw [hf.phase_of_zero x, E.weight_relabel w (show pr z = pr 0 by simp [hz])]
    simp

lemma psi (E : Geo) (z) :
    Realizes E 1 z (E.T.psi z) (atom (-pr z)) where
  sec := E.T.sec_psi z
  effective := atom_nonneg _
  deg := degree_atom _
  abel := abelSum_atom _
  order x := by
    by_cases hz : pr x = -pr z
    · have h := ((E.T.sec_psi z).hol x).ana
      rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero]
      · simp [hz]
      · simp [hz]
      · rw [(E.T.deriv_trace_psi_period (show pr (x+z) = 0 by simp [hz])).deriv]
        simp
    rw [atom_ne hz, WithTop.coe_zero, order_zero_iff (E.T.sec_psi z)]
    simpa [← eq_neg_iff_add_eq_zero] using hz
  norm w := by
    refine ⟨Real.exp (E.logN w (pr z)), Real.exp_pos _, ?_⟩
    intro x hx
    have he : pr x ≠ -pr z := fun h => hx (by simp [h])
    rw [E.cost_psi, green_atom E w he, sub_neg_eq_add]

lemma prod_psi (E : Geo) {ι : Type*} (s : Finset ι) (a : ι → Z) :
    Realizes E s.card (∑ i ∈ s, a i) (fun x => ∏ i ∈ s, E.T.psi (a i) x)
      (∑ i ∈ s, atom (-pr (a i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, Finset.sum_empty, Finset.prod_empty]
    exact degree_zero (E.T.sec_const 1) (fun h => one_ne_zero (congrFun h 0))
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      Finset.sum_insert hi, Finset.prod_insert hi]
    exact ((psi E (a i)).mul ih).adjust (add_comm ..) rfl

lemma of_sec (hf : E.T.Sec d z f) (ne : f ≠ 0) :
    ∃ D, Realizes E d z f D := by
  obtain ⟨n,a,l,c,rfl,hl,rfl,hc,h⟩ := hf.factor ne
  rw [funext h]
  have hz := degree_zero ((E.T.sec_phase_sq hl).const_mul c) (fun k => hc (by simpa using congrFun k 0))
  exact ⟨_, (hz.mul (prod_psi E Finset.univ a)).adjust (by simp) rfl⟩

lemma exists_sec (E : Geo) (D : Divisor) (h : 0 ≤ D) (z : Z) (hz : abelSum D = -pr z) :
    ∃ f, Realizes E (degree D) z f D := by
  revert z
  refine induction_nonneg (motive := fun D => ∀ z, abelSum D = -pr z →
    ∃ f, Realizes E (degree D) z f D) ?_ ?_ D h
  · intro z hz
    rw [map_zero]
    have hz' : pr z = 0 := by simpa using hz.symm
    exact ⟨_, degree_zero (E.T.sec_phase_sq hz') (fun k => by simpa using congrFun k 0)⟩
  · intro D _ ih P z hz
    rw [map_add, abelSum_atom] at hz
    obtain ⟨f,hf⟩ := ih (z + P.up) (by rw [map_add, pr_up]; rw [neg_add, ← hz]; abel)
    have hp := psi E (-P.up)
    rw [map_neg, pr_up, neg_neg] at hp
    exact ⟨_, (hf.mul hp).adjust (by simp) (by simp)⟩

end Realizes
end OAI.NumberTheory.ShaFiniteness.Jets
