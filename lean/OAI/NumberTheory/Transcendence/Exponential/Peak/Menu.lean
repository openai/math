module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Rational
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Tube
import OAI.NumberTheory.Transcendence.MixedTate.AV.CommonAffine

/-! # A finite menu of bridges -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Exponential.Peak.Dagger

open Transport

variable {p : ℕ} [Fact p.Prime] {ρ : qbar →+* ℂ_[p]}
  {G H : AGp (Sp qbar)}
  (f : Dagger G H ρ)
  (d : Finset H.ratPt)

/-- The charts l and r match under f with allowed translations d. -/
structure Fits (l : AChart H.alg.π) (r : AChart G.alg.π) : Prop where
  domain : ∀ x ∈ unitDomain ρ r, x ∈ f.U
  target : ∀ x ∈ unitDomain ρ r, ∀ a ∈ d, (f.geo x + H.ratMap _ a).val.support ∈ l.U

private def opens (l : AChart H.alg.π) : Set H.alg.X :=
  ⋂ a ∈ d, (H.ratTranslation a).hom ⁻¹' l.U

private lemma cover (s : Finset H.alg.X) :
    ∃ l, ↑s ⊆ opens d l := by
  classical
  obtain ⟨U, ha, hu⟩ := H.commonAffine
    (Finset.image₂ (fun a x => (H.ratTranslation a).hom x) d s)
  obtain ⟨l, rfl⟩ := AChart.exists_chart H.alg.π ha
  exact ⟨l, fun x hx => Set.mem_iInter₂.mpr fun _ ha => hu (Finset.mem_image₂_of_mem ha hx)⟩

lemma exists_fits (m : Model G ρ) (hu : ∀ x ∈ m.tube, x ∈ f.U)
    {μ} (h : Mass μ) {ε : ℝ} (he : 0 < ε) :
    ∃ l r, f.Fits d l r ∧ μ (m.tube \ unitDomain ρ r) < ε := by
  obtain ⟨r, hr, h₁⟩ := m.choose_domain h (half_pos he)
  have := H.noetherianSpace
  obtain ⟨l, b, h₂, hb⟩ := Mass.choose_preimage (opens d)
    (fun l => isOpen_biInter_finset fun a _ =>
      l.U.isOpen.preimage (H.ratTranslation a).hom.continuous) (cover d) h
    (fun x => (f.geo x).val.support) _ _
    (f.covers r (fun _ hx => hu _ (hr hx))) (half_pos (half_pos he))
  obtain ⟨r', sub, h₃⟩ := merge_rational r h b (fun S hs => (hb S hs).1)
    (half_pos (half_pos he))
  refine ⟨l, r', ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨S, hs, hxs⟩ := Set.mem_iUnion₂.mp (sub hx)
    exact hu _ (hr (isRational.subset_domain r (hb S hs).1 hxs))
  · intro x hx a ha
    obtain ⟨S, hs, hxs⟩ := Set.mem_iUnion₂.mp (sub hx)
    rw [← AGp.ratTranslation_support]
    exact Set.mem_iInter₂.mp ((hb S hs).2 hxs) a ha
  · apply (h.sdiff_triangle _ (unitDomain ρ r) _).trans_lt
    have := (h.sdiff_triangle ..).trans_lt (add_lt_add h₂ h₃)
    linarith

/-- Uniform approximation evaluated on Artin points, given an integral
test polynomial on l and an allowed translation. -/
@[expose] def Approximates (l : AChart H.alg.π) (r : AChart G.alg.π)
    (F : MvPolynomial l.I ℂ_[p]) (a : H.ratPt) (g : MvPolynomial r.I qbar)
    (error : ℝ) : Prop :=
  ∀ {A : Type} [NormedCommRing A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A]
    [FiniteDimensional ℂ_[p] A] [NormOneClass A] [IsUltrametricDist A]
    (π : A →ₐ[ℂ_[p]] ℂ_[p]) (x : points G ρ A), red G π x ∈ unitDomain ρ r →
    (∀ i, ‖r.ev x.val i‖ ≤ 1) →
    ‖MvPolynomial.aeval (l.ev (f.artin x + H.ratMap _ a).val) F -
      MvPolynomial.aeval (r.ev x.val) (g.map ρ)‖ ≤ error

structure Bridge (l : AChart H.alg.π) (r : AChart G.alg.π) (C : ℝ) : Prop extends
    f.Fits d l r where
  nonneg : 0 ≤ C
  pull (N : ℝ) (hN : 1 ≤ N) (F : MvPolynomial l.I ℂ_[p]) (hF : ∀ e, ‖F.coeff e‖ ≤ 1) (a) (ha : a ∈ d) :
    ∃ g, SmallPoly (C * N) g ∧ f.Approximates l r F a g (Real.exp (-N))

variable {f d} {l : AChart H.alg.π} {r : AChart G.alg.π}

lemma Bridge.mono {C C' : ℝ} (h : f.Bridge d l r C) (le : C ≤ C') :
    f.Bridge d l r C' where
  toFits := h.toFits
  nonneg := h.nonneg.trans le
  pull N hN F hF a ha := by
    obtain ⟨g, small, approx⟩ := h.pull N hN F hF a ha
    exact ⟨g, small.mono (mul_le_mul_of_nonneg_right le (zero_le_one.trans hN)), approx⟩

lemma Fits.bridge (h : f.Fits d l r) : ∃ l' C, f.Bridge d l' r C := by
  choose z hz using fun a : d => fun i => f.sections r h.domain
    ((H.ratTranslation a).hom.rawMap (l.z i)) fun x hx => by
      apply Scheme.RegAt.map
      apply l.reg i
      rw [AGp.ratTranslation_support]
      exact h.target x hx _ a.property
  obtain ⟨t, ht, b, hb, rate⟩ := Series.exists_uniform_rate ρ
    (fun ai : d × l.I => z ai.1 ai.2)
  let C := max 2 (1 / b)
  have C2 : 2 ≤ C := le_max_left ..
  refine ⟨l.scale t ht, C, ⟨h.domain, h.target⟩, by linarith, ?_⟩
  intro N hN F hF a ha
  obtain ⟨g, small, approx⟩ := Series.approximate ρ (z ⟨a, ha⟩)
    (fun i => rate (⟨a, ha⟩, i)) hb.le (C * N)
    (C2.trans (le_mul_of_one_le_right (by linarith) hN)) hF
  refine ⟨g, small, ?_⟩
  intro A _ _ _ _ _ _ π x hx hnorm
  refine (approx _ hnorm _ (fun i => ?_)).trans ?_
  · rw [AChart.scale_ev, AGp.pt.property, Sp.toRingHom_map, Sp.toRingHom_pt, RingHom.comp_apply]
    apply Series.represents_of_hasSum
    rw [← AGp.pt_ratTranslation, AChart.ev, Scheme.pt.eval_pt]
    exact hz ⟨a, ha⟩ i π x hx
  · rw [Real.exp_le_exp, neg_le_neg_iff, ← mul_assoc]
    exact le_mul_of_one_le_left (zero_le_one.trans hN) ((div_le_iff₀' hb).mp (le_max_right ..))

variable (f d)

theorem finite_menu (m : Model G ρ) (hu : ∀ x ∈ m.tube, x ∈ f.U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (C : ℝ) (S : Set (AChart H.alg.π × AChart G.alg.π)), S.Finite ∧
      ∀ μ, Mass μ → ∃ l r, (l, r) ∈ S ∧ f.Bridge d l r C ∧ μ (m.tube \ unitDomain ρ r) < ε := by
  let T := { t : (AChart H.alg.π × AChart G.alg.π) × ℝ // f.Bridge d t.1.1 t.1.2 t.2 }
  obtain ⟨s, hs⟩ := Mass.finite_test (ε := ε)
    (fun t : T => m.tube \ unitDomain ρ t.val.1.2) (by
      intro μ h
      obtain ⟨_, r, fits, e⟩ := f.exists_fits d m hu h he
      obtain ⟨l, C, b⟩ := fits.bridge
      exact ⟨⟨((l, r), C), b⟩, e⟩)
  obtain ⟨C, hc⟩ := (s.finite_toSet.image (fun t => t.val.2)).bddAbove
  refine ⟨C, _, s.finite_toSet.image (fun t => t.val.1), fun μ h => ?_⟩
  obtain ⟨t, ht, e⟩ := hs μ h
  exact ⟨t.val.1.1, t.val.1.2, ⟨t, ht, rfl⟩, t.property.mono (hc ⟨t, ht, rfl⟩), e⟩

end OAI.NumberTheory.Transcendence.Exponential.Peak.Dagger
