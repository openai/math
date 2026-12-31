module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Tilt
import Mathlib.Tactic.Linarith

/-!
# Support transport

Replacement for the martingale lemma in P2 §U4, for our uses.
Given a point of the middle support, there are means on each endpoint
with weighted expectations ≥ the prescribed center for all oriented
observables (and = for the marked ones). Further, any nonnegative
maximum of zero slack that vanishes at the prescribed center vanishes
also on the endpoint supports of this plan.

We also show an endpoint-to-center support matching principle for
coordinates with all calls of zero slack. In particular this applies
to probes along the branched chart in §U5.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Comparison

open Set

variable {X Y Z : Type}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (C : Comparison X Y Z) {f g : Triple X Y Z}

/-- Transported means. -/
structure Plan (y : Y) where
  L : Mean X
  R : Mean Z
  bound (f : Triple X Y Z) : C.Tilt f →
    m f y ≤ (1-C.t) * L.expect (l f) + C.t * R.expect (r f)

section Existence

variable [CompactSpace X] [CompactSpace Z]

/-- A single tilted observable can always be increased on going to the
weighted pair of endpoints. Otherwise we subtract the two maxima
(as deterministic affine triple) and take the positive part. -/
private lemma feasible (y : Y) (hy : y ∈ C.mid.support) (hf : C.Tilt f) :
    ∃ x z, m f y ≤ (1-C.t) * l f x + C.t * r f z := by
  have := C.left.nonempty
  have := C.right.nonempty
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_l hf.continuous).continuousOn
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_r hf.continuous).continuousOn
  let p := (f + C.aff (-l f x) (-r f z)) ⊔ 0
  have hp : C.Tilt p := (hf.add (C.basic_aff _ _).tilt).join C.tilt_zero
  have lp : l p = fun _ => 0 := funext fun u =>
    max_eq_right (sub_nonpos.mpr (hx (mem_univ u)))
  have rp : r p = fun _ => 0 := funext fun u =>
    max_eq_right (sub_nonpos.mpr (hz (mem_univ u)))
  have cp := continuous_m hp.continuous
  have nn : ∀ u, 0 ≤ m p u := fun _ => le_max_right _ _
  have eq := le_antisymm (by simpa [slack_eq,lp,rp] using hp.nonneg) (C.mid.nonneg cp nn)
  have e := hy _ cp nn eq
  change max (m f y + ((1-C.t)*(-l f x) + C.t*(-r f z))) 0 = 0 at e
  exact ⟨x,z, by linarith only [(max_le_iff.mp e.le).1]⟩

theorem plan (y : Y) (hy : y ∈ C.mid.support) : Nonempty (C.Plan y) := by
  let cost f (w : X × Z) := (1-C.t) * l f w.1 + C.t * r f w.2 - m f y
  obtain ⟨μ,hμ⟩ := Mean.feasible (fun g => ∃ f, C.Tilt f ∧ cost f = g)
    ⟨_, C.tilt_zero, funext fun _ => by simp [cost,l,m,r]⟩
    (by
      rintro _ _ ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩
      exact ⟨_, hf.add hg, funext fun _ => by simp [cost,l,m,r]; ring⟩)
    (by
      rintro a _ ha ⟨_,hf,rfl⟩
      exact ⟨_, hf.smul ha, funext fun _ => by simp [cost,l,m,r]; ring⟩)
    (by
      rintro _ ⟨_,hf,rfl⟩
      obtain ⟨x,z,h⟩ := C.feasible y hy hf
      exact ⟨(x,z), sub_nonneg.mpr h⟩)
  refine ⟨μ.map _ continuous_fst, μ.map _ continuous_snd, fun f hf => ?_⟩
  have cl := continuous_l hf.continuous
  have cr := continuous_r hf.continuous
  rw [μ.expect_map _ _ cl, μ.expect_map _ _ cr]
  have cc : Continuous (cost f) :=
    ((continuous_const.mul (cl.comp continuous_fst)).add
     (continuous_const.mul (cr.comp continuous_snd))).sub continuous_const
  simpa only [cost, Mean.expect_sub, Mean.expect_const, Mean.expect_add,
    Mean.expect_const_mul, sub_nonneg] using hμ _ cc ⟨_,hf,rfl⟩

end Existence

variable {C} {y : Y}

lemma Plan.eq (P : C.Plan y) (hf : C.Tilt f) (hn : C.Tilt (-f)) :
    (1-C.t) * P.L.expect (l f) + C.t * P.R.expect (r f) = m f y := by
  refine le_antisymm ?_ (P.bound _ hf)
  have e := P.bound _ hn
  change -m f y ≤ (1-C.t) * P.L.expect (fun u => -l f u) +
    C.t * P.R.expect (fun u => -r f u) at e
  rwa [Mean.expect_neg, Mean.expect_neg, mul_neg, mul_neg, ← neg_add, neg_le_neg_iff] at e

lemma Plan.zero (P : C.Plan y) (hf : C.Tilt f) (tight : C.slack f = 0)
    (nonneg : ∀ i, 0 ≤ f i) (zero : m f y = 0) :
    (∀ x ∈ P.L.support, l f x = 0) ∧ (∀ z ∈ P.R.support, r f z = 0) := by
  have cl := continuous_l hf.continuous
  have cr := continuous_r hf.continuous
  have nl := P.L.nonneg cl fun _ => nonneg _
  have nr := P.R.nonneg cr fun _ => nonneg _
  have t₁ := sub_pos.mpr C.mem.2
  obtain ⟨el,er⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg t₁.le nl)
    (mul_nonneg C.mem.1.le nr)).mp ((P.eq hf (hf.neg tight)).trans zero)
  exact ⟨fun _ hx => hx _ cl (fun _ => nonneg _) ((mul_eq_zero.mp el).resolve_left t₁.ne'),
    fun _ hz => hz _ cr (fun _ => nonneg _) ((mul_eq_zero.mp er).resolve_left C.mem.1.ne')⟩

section Reverse

variable [CompactSpace Y] (C)

/-- Given a point of the left support, choose a middle point
simultaneously approximating the strict negativity of any number
of nonpositive tilted tests there. -/
private lemma approx_left (x : X) (hx : x ∈ C.left.support) :
    ∃ y, ∀ f, C.Tilt f → (∀ i, f i ≤ 0) → l f x < 0 → y ∈ closure {v | m f v < 0} := by
  let I := {f // C.Tilt f ∧ (∀ i, f i ≤ 0) ∧ l f x < 0}
  have : Nonempty I := ⟨_, C.tilt_const (-1), fun _ => neg_nonpos.mpr zero_le_one,
    neg_neg_of_pos zero_lt_one⟩
  obtain ⟨y,hy⟩ := Mean.simultaneous (fun (i : I) y => y ∈ closure {v | m i.val v < 0})
    (fun _ => isClosed_closure)
    (by
      rintro ⟨f,hf,np,neg⟩
      suffices e : ∃ v, m f v < 0 from e.imp fun _ hv => subset_closure hv
      by_contra! hn
      have nn := C.mid.nonneg (continuous_m hf.continuous) hn
      have nl := C.left.le (continuous_l hf.continuous) (fun _ => np _)
      have nr := C.right.le (continuous_r hf.continuous) (fun _ => np _)
      have eq : C.left.expect (l f) = 0 := by
        by_contra h
        have slack := hf.nonneg
        rw [slack_eq] at slack
        linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr C.mem.2) (nl.lt_of_ne h),
          mul_nonpos_of_nonneg_of_nonpos C.mem.1.le nr, nn, slack]
      exact neg.ne (neg_eq_zero.mp (hx (fun u => -l f u)
        (continuous_l hf.continuous).neg (fun u => neg_nonneg.mpr (np _))
        (by rw [Mean.expect_neg, eq, neg_zero]))))
    (by
      rintro ⟨f,hf,np,neg⟩ ⟨g,hg,np',neg'⟩
      refine ⟨⟨_,hf.join hg,fun i => max_le (np i) (np' i), max_lt neg neg'⟩, ?_⟩
      change ∀ y ∈ closure {v | max (m f v) (m g v) < 0}, _
      exact fun y hy => ⟨closure_mono (show {v | max (m f v) (m g v) < 0} ⊆ {v | m f v < 0} from
        fun v (hv : max (m f v) (m g v) < 0) => (max_lt_iff.mp hv).1) hy,
        closure_mono (show {v | max (m f v) (m g v) < 0} ⊆ {v | m g v < 0} from
          fun v (hv : max (m f v) (m g v) < 0) => (max_lt_iff.mp hv).2) hy⟩)
  exact ⟨y,fun f a b c => hy ⟨f,a,b,c⟩⟩

/-- Any left support point can be matched simultaneously at the middle
on coordinates with all (put) calls tight. -/
lemma match_left (x : X) (hx : x ∈ C.left.support) :
    ∃ y, ∀ f, C.Tilt f → C.Tilt (-f) →
      (∀ c, C.slack (fun i => max (c - f i) 0) = 0) → m f y = l f x := by
  obtain ⟨y,hy⟩ := C.approx_left x hx
  refine ⟨y,fun f hf hn e => ?_⟩
  have put (c : ℝ) : C.Tilt (fun i => -max (c - f i) 0) :=
    (((C.tilt_const c).add hn).join C.tilt_zero).neg (e c)
  have cf := continuous_m hf.continuous
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    exact closure_minimal
      (show {v | -max (c - m f v) 0 < 0} ⊆ {v | m f v ≤ c} from fun v (h : -max (c - m f v) 0 < 0) =>
        (sub_pos.mp ((lt_max_iff.mp (neg_neg_iff_pos.mp h)).resolve_right
          (lt_irrefl _))).le)
      (isClosed_le cf continuous_const)
      (hy _ (put c) (fun _ => neg_nonpos.mpr (le_max_right ..))
        (neg_neg_of_pos ((sub_pos.mpr hc).trans_le (le_max_left ..))))
  · by_contra! h
    obtain ⟨c,h₁,h₂⟩ := exists_between h
    apply h₁.not_ge
    exact closure_minimal
      (show {v | c - m f v + -max (c - m f v) 0 < 0} ⊆ {v | c ≤ m f v} from
        fun v (hv : c - m f v - max (c - m f v) 0 < 0) =>
        (sub_neg.mp ((lt_max_iff.mp (sub_neg.mp hv)).resolve_left (lt_irrefl _))).le)
      (isClosed_le continuous_const cf)
      (hy _ (((C.tilt_const _).add hn).add (put c))
        (fun _ => sub_nonpos.mpr (le_max_left ..))
        (sub_neg.mpr ((sub_neg.mpr h₂).trans_le (le_max_right ..))))

end Reverse

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Comparison
