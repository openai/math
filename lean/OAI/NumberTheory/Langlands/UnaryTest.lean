module

public import OAI.NumberTheory.Langlands.BracketMarks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules

/-!
# Direct order tests

Relating Paper 3 eq:divisortest for a unary marker (multiplier tests) with Paper 2
fc:pairing:order (membership). Multiplier tests can be turned into the latter
on enlargement to finite unions of compact orbits and increasing the error (by
changing the profile to a constant multiple of the characteristic function).
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands.FundamentalCurve Sites

variable {k : Type} [CommRing k] {D : Display k}

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

variable {P : Type} [AddCommGroup P] [Module ℝ P]

/-- Membership in the two ideals. -/
structure Direct (L : Orders D P) (s : L.S) (X : D.Test)
    (N : ℝ) (p e : P) (u : (L.O s X)ˣ) : Prop where
  fit : L.Fits s p
  fit_err : L.Fits s e
  pos : Reg.val u.val ∈ (L.ideal s (N • (p - e))).on X
  neg : Reg.val (u⁻¹).val ∈ (L.ideal s (N • (-p - e))).on X

variable [Lattice P] {L : Orders D P} [L.Law] {s : L.S} {X : D.Test}
variable {N : ℝ} {p e : P} {u : (L.O s X)ˣ}

lemma Direct.test (h : L.Direct s X N p e u) :
    L.Test s X N p e u where
  fit := h.fit
  fit_err := h.fit_err
  pos := Bound.of_mem ((h.fit.sub h.fit_err).smul _) h.pos
  neg := Bound.of_mem ((h.fit.neg.sub h.fit_err).smul _) h.neg


lemma Test.direct {d : P} (h : L.Test s X N p e u)
    (hd : L.Fits s d)
    (hm : 1 ∈ (L.ideal s (-(N • (d - e)))).on X) :
    L.Direct s X N p d u := by
  have step {p} {x : L.O s X} (hx : L.Bound s (N • (p - e)) X x) :
      Reg.val x ∈ (L.ideal s (N • (p - d))).on X := by
    have := (hx.shift ((hd.sub h.fit_err).smul N).neg).mul_mem hm
    rwa [mul_one, ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_right] at this
  exact ⟨h.fit, hd, step h.pos, step h.neg⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Fracs

open HeckeLFunctions Orders TopologicalSpace
open scoped CompactlySupported

variable {Y : Type} [TopologicalSpace Y] {M : Marks Y D}
variable {s t : Compacts Y} {p r e d : C_c(Y, ℝ)} {N : ℝ}
variable (h : M.Fracs)
include h

lemma negative_one (hp : M.orders.Fits s p) (hp' : ∀ y ∈ s, 0 < p y)
    (X : D.Test) :
    1 ∈ (M.orders.ideal s (-p)).on X := by
  let := h.orders_law
  have hz (y) (hy : y ∉ s) : p y = 0 :=
    not_ne_iff.mp fun hn => hy (hp (subset_closure hn))
  have hp₀ : 0 ≤ p := fun y => by
    by_cases hy : y ∈ s
    · exact (hp' y hy).le
    · exact (hz y hy).ge

  have hb := Pattern.profile_bulge hp
  have he : (Pattern.baseOn s).Envelope (.bulge s p) := by
    refine ⟨⟨hb.continuous, ?_⟩, fun y hy => ?_⟩
    · rw [hb.carrier, funext (Pattern.bulge_of_nonneg _ hp₀)]
      exact Set.Subset.antisymm hp fun y hy => subset_closure (hp' y hy).ne'
    · rw [Pattern.bulge_of_nonneg _ hp₀]
      exact hp' y hy
  obtain ⟨x, hx, hx'⟩ := h.sandwich X he
  have ht := h.patch_le_basic hx'
  rw [hb.foot] at ht
  have hu : IsUnit (M.orders.inc s X x) := Reg.inc_unit ht
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  rw [mul_comm] at hv
  have hm : Reg.val (M.orders.inc s X x) ∈ (M.orders.M s).on X := by
    change _ ∈ (M.frac s 0).on _
    rw [h.frac_zero]
    exact Display.Eqn.mem_frac_of_mem hx
  have := (h.upper_bound hp hp₀ hx' hv).mult.mul_mem hm
  rwa [← map_mul, hv, map_one] at this

lemma direct_of_pos (hN : 0 < N) {X : D.Test} {u : (M.orders.O s X)ˣ}
    (hu : M.orders.Test s X N p e u)
    (hd : M.orders.Fits s d) (he : ∀ y ∈ s, e y < d y) :
    M.orders.Direct s X N p d u := by
  let := h.orders_law
  exact hu.direct hd (h.negative_one ((hd.sub hu.fit_err).smul N)
    (fun y hy => mul_pos hN (sub_pos.mpr (he y hy))) _)

lemma direct_constant (hst : s ≤ t)
    (r : C_c(Y, ℝ))
    (hd : M.orders.Fits t d) (hd₁ : ∀ y ∈ t, d y = 1) :
    letI := h.orders_law
    ∃ C : ℝ, 0 < C ∧ ∀ {X p N ε} {u : (M.orders.O s X)ˣ}, 0 < N → 0 < ε →
        M.orders.Test s X N p (ε • r) u →
        M.orders.Direct t X N p ((ε * C) • d)
          (unitsMap (M.orders.res hst X) u) := by
  let := h.orders_law
  obtain ⟨c, hc⟩ := (t.isCompact.image r.continuous).bddAbove
  obtain ⟨C, hC, hC'⟩ : ∃ C, 0 < C ∧ c < C := by
    obtain ⟨C, hC⟩ := exists_gt (max 0 c)
    exact ⟨C, max_lt_iff.mp hC⟩
  refine ⟨C, hC, ?_⟩
  intro X p N ε u hN hε hu
  refine h.direct_of_pos hN (hu.res hst) (hd.smul _) (fun y hy => ?_)
  change ε * r y < _ * d y
  rw [hd₁ y hy, mul_one]
  exact mul_lt_mul_of_pos_left (lt_of_le_of_lt (hc ⟨y,hy,rfl⟩) hC') hε

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Fracs

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open TopologicalSpace
open scoped CompactlySupported

variable (G : Ground) [G.Places] [G.OrbitRules]

lemma orbit_enlargement (s : Compacts G.Pt) :
    ∃ (t : Compacts G.Pt) (d : C_c(G.Pt, ℝ)), s ≤ t ∧
      (∃ a : Finset (Option Nat.Primes), (t : Set G.Pt) = ⋃ v ∈ a, G.place ⁻¹' {v}) ∧
      tsupport d ⊆ (t : Set G.Pt) ∧ (∀ y ∈ t, d y = 1) ∧ 0 ≤ d := by
  have : T2Space G.Pt := OrbitRules.t2
  obtain ⟨a,ha⟩ := s.isCompact.elim_finite_subcover _ OrbitRules.open_fiber
    (fun y _ => Set.mem_iUnion.mpr ⟨G.place y, rfl⟩)
  let t : Compacts G.Pt := ⟨_, a.finite_toSet.isCompact_biUnion
    (fun v _ => OrbitRules.compact v)⟩
  have ho : IsClopen (t : Set G.Pt) :=
    ⟨t.isCompact.isClosed, isOpen_biUnion (fun v _ => OrbitRules.open_fiber v)⟩
  let f := (t : Set G.Pt).indicator fun _ => (1 : ℝ)
  have hf : Continuous f := continuous_const.indicator (by rw [ho.frontier_eq]; simp)
  have hs : Function.support f ⊆ (t : Set G.Pt) := Set.support_indicator_subset
  refine ⟨t, ⟨⟨f,hf⟩, .of_support_subset_isCompact t.isCompact hs⟩,
    ha, ⟨a,rfl⟩, closure_minimal hs t.isCompact.isClosed,
    fun y hy => Set.indicator_of_mem hy (fun _ => (1 : ℝ)), ?_⟩
  exact Set.indicator_nonneg (fun _ _ => zero_le_one)

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
