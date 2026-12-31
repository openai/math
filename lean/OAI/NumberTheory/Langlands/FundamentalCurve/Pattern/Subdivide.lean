module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.ProfileRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Thin

/-!
# Subdivision of a profile

The thin-increment geometry used in `fc:binary:inverse`. An additive
bound can be checked using only increments that are arbitrarily thin,
at locations in the profile's carrier.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open TimeGroup Set Filter Topology
open scoped NNReal

private theorem IsCutoff.byPoint {X : Type*} [TopologicalSpace X] {a b : Pattern X}
    (ha : a.IsCutoff) (hb : b.IsCutoff) (h : ∀ x, a x = b x) : a = b :=
  ext' (by rw [← ha.tsupport_eq, ← hb.tsupport_eq, funext h]) h

variable {K : Type*} [Group K] [TopologicalSpace K] [CylRules K]
local notation "Z" => TimeGroup K

theorem frequently_thin_profile [T2Space K] (x : Z) :
    ∃ᶠ H in thin x, H.IsProfile ∧ H ≠ 0 := by
  intro h
  obtain ⟨s, hs, k⟩ := eventually_thin.mp h
  have nn : s ∈ 𝓝ˢ (single x 0).hypo := by
    rw [single_zero, mem_nhdsSet_iff_forall]
    rintro ⟨y, t⟩ ⟨rfl : y = x, l, r⟩
    have : t = 0 := le_antisymm r l
    subst t
    exact hs
  obtain ⟨H, e, q, l⟩ := canBlend_cyl.exists_envelope_hypo nn
  exact k H l ⟨⟨e.cutoff, q⟩, e.ne_zero (single_ne_zero _ _)⟩

private theorem attenuate {a : Pattern Z} (ha : a.IsProfile)
    {u : Z → ℝ} (hu : CylSmooth u) (h : ∀ x, 0 ≤ u x) :
    ∃ b : Pattern Z, b.IsProfile ∧ b.carrier ⊆ tsupport u ∧ ∀ x, b x = u x * a x := by
  exact ⟨cutoff (u * a.height) ((CylRules.continuous hu).mul ha.cutoff.continuous)
    (fun _ => mul_nonneg (h _) (a.nonneg _)) ha.cylTest.hasCompactSupport.mul_left,
    ⟨isCutoff_cutoff .., CylRules.mul hu ha.smooth⟩, tsupport_mul_subset_left, fun _ => rfl⟩

/-- Carve any profile into a part supported locally and a part
vanishing on a neighborhood, by a common cutoff. -/
theorem exists_carver {x : Z} {s} (hs : s ∈ 𝓝 x) :
    ∃ t ∈ 𝓝 x, ∀ a : Pattern Z, a.IsProfile →
      ∃ b c : Pattern Z, b.IsProfile ∧ c.IsProfile ∧ a = b + c ∧
        b.carrier ⊆ s ∧ ∀ y ∈ t, c y = 0 := by
  obtain ⟨u, hu, su, h, k⟩ := CylRules.bump x hs
  refine ⟨_, k, fun a ha => ?_⟩
  obtain ⟨b, pb, sb, hb⟩ := attenuate ha hu.cylSmooth (fun _ => (h _).1)
  obtain ⟨c, pc, _, hc⟩ := attenuate ha (CylRules.sub (CylRules.const 1) hu.cylSmooth)
    (fun _ => sub_nonneg.mpr (h _).2)
  simp only [Pi.sub_apply] at hc
  refine ⟨b, c, pb, pc, ha.cutoff.byPoint (pb.add pc).cutoff ?_, sb.trans su, ?_⟩
  · intro y
    rw [add_apply, hb, hc, sub_mul, one_mul, add_sub_cancel]
  · intro y hy
    simp [hc, show u y = 1 from hy]

private theorem of_small (Q : Pattern Z → Prop)
    (add : ∀ a b, a.IsProfile → b.IsProfile → Q a → Q b → Q (a + b))
    (s : Set Z) {ε : ℝ} (h : 0 < ε)
    (small : ∀ a : Pattern Z, a.carrier ⊆ s → (∀ x, a x ≤ ε) → a.IsProfile → Q a)
    (a : Pattern Z) (sub : a.carrier ⊆ s) (ha : a.IsProfile) : Q a := by
  obtain ⟨B, -, bd⟩ := a.bdd
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ε)
  let d : ℝ≥0 := n + 1
  have hd : 0 < d := add_pos_of_nonneg_of_pos (by simp) zero_lt_one
  let b := d⁻¹ • a
  have hb := ha.smul (inv_pos.mpr hd)
  have q : Q b := by
    refine small b sub ?_ hb
    intro x
    have nd : (n : ℝ) ≤ d := by simp [d]
    rw [smul_apply, NNReal.coe_inv]
    exact (inv_mul_le_iff₀ (show (0 : ℝ) < d from hd)).mpr
      ((bd x).trans ((div_le_iff₀ h).mp (hn.le.trans nd)))
  have all (m : ℕ) : Q (((m : ℝ≥0) + 1) • b) := by
    induction m with
    | zero => simpa using q
    | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul]
      exact add _ _ (hb.smul (by simp)) hb ih q
  simpa [b, ← mul_smul, show (n : ℝ≥0) + 1 = d from rfl, hd.ne'] using all n

theorem IsProfile.additive_induction {a : Pattern Z} (ha : a.IsProfile)
    (Q : Pattern Z → Prop) (zero : Q 0)
    (add : ∀ b c, b.IsProfile → c.IsProfile → Q b → Q c → Q (b + c))
    (loc : ∀ x ∈ a.carrier, ∀ᶠ H in thin x, H.IsProfile → Q H) :
    Q a := by
  let Carve (t : Set Z) := ∀ b : Pattern Z, b.IsProfile →
    ∃ u v : Pattern Z, u.IsProfile ∧ v.IsProfile ∧ b = u + v ∧ Q u ∧
      ∀ x ∈ t, v x = 0
  suffices k : Carve a.carrier by
    obtain ⟨u, v, -, pv, e, q, h⟩ := k a ha
    have sub : v.carrier ⊆ a.carrier := by rw [e]; exact subset_union_right
    have vz : v = 0 := by
      apply pv.cutoff.byPoint isCutoff_zero
      intro x
      by_cases hx : x ∈ v.carrier
      · exact h x (sub hx)
      · exact of_notMem hx
    rw [e, vz, add_zero]; exact q
  refine a.isCompact.induction_on ?_ ?_ ?_ ?_
  · exact fun b pb => ⟨0, b, isProfile_zero, pb, (zero_add _).symm, zero,
      fun _ h => h.elim⟩
  · intro s t sub k b pb
    obtain ⟨u, v, pu, pv, e, q, h⟩ := k b pb
    exact ⟨u, v, pu, pv, e, q, fun _ hx => h _ (sub hx)⟩
  · intro s t ks kt b pb
    obtain ⟨u, v, pu, pv, e, q, h⟩ := ks b pb
    obtain ⟨w, r, pw, pr, e', q', h'⟩ := kt v pv
    refine ⟨_, _, pu.add pw, pr, by rw [add_assoc, ← e', ← e], add _ _ pu pw q q', ?_⟩
    rintro x (hx|hx)
    · specialize h x hx
      rw [e', add_apply, add_eq_zero_iff_of_nonneg (w.nonneg _) (r.nonneg _)] at h
      exact h.2
    · exact h' x hx
  · intro x hx
    obtain ⟨s, hs, _, h, small⟩ := eventually_thin_iff.mp (loc x hx)
    obtain ⟨t, ht, k⟩ := exists_carver hs
    refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, fun b pb => ?_⟩
    obtain ⟨u, v, pu, pv, e, sub, hv⟩ := k b pb
    exact ⟨_, _, pu, pv, e, of_small Q add s h small u sub pu, hv⟩

theorem IsProfile.thin_induction {a : Pattern Z} (ha : a.IsProfile)
    (P : Pattern Z → Prop) (zero : P 0)
    (step : ∀ x ∈ a.carrier, ∀ᶠ H in thin x, H.IsProfile →
      ∀ b : Pattern Z, b.IsProfile → b + H ≤ a → P b → P (b + H)) :
    P a := by
  let Q H := ∀ b : Pattern Z, b.IsProfile → b + H ≤ a → P b → P (b + H)
  suffices h : Q a by simpa using h 0 isProfile_zero (by simp) zero
  apply ha.additive_induction Q _ _ step
  · exact fun _ _ _ h => by simpa
  · intro u v pu _ qu qv b pb h p
    rw [← add_assoc] at *
    exact qv _ (pb.add pu) h (qu b pb ((le_add_of_nonneg_right (zero_le _)).trans h) p)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
