module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Cleared
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Notebook.Prefixes
public import OAI.NumberTheory.Langlands.LatticeModifications.PointLease
public import OAI.NumberTheory.Langlands.LatticeModifications.Capture
import OAI.NumberTheory.Langlands.LatticeModifications.Width
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Uniform array pressure of point jobs

A lease can be capitalized over all evaluations at once, with literal same
arrays throughout: countable probe production + pressure capture. Gives
the profile through arbitrary macro/long widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Filter Topology PressureStat
open scoped Ac

variable {I : Type} {X : I → Type} {E : Type*} {U : UFrame I}
variable [GenericKit.{0}] {C : E → Ac.{0}}
  [∀ e, Abel (C e)] [∀ e, TauDepth (C e)] [∀ e, Measured (C e)] [∀ e, LengthComplete (C e)]

/-- Simultaneous lease. -/
structure Theme (X : I → Type) where
  area : ∀ i, ℝ → Set (X i)
  r : ℝ → ℝ

namespace Theme

variable (p : Theme X) (N : Notebook C X)

def tickets (q : ℝ) (g : Gauge U) : Ticket X :=
  fun _ => {x | x.2 ∈ p.area x.1 (g.w x.1 * q⁻¹)}

def fee (q h : ℝ) := q⁻¹ * ∫ t in (0 : ℝ)..h*q, p.r t

def lease (e : I → E) : Lease (N.cap e) := ⟨p.area,p.r⟩

abbrev job (e : I → E) := (p.lease N e).job

def Cert (U : UFrame I) (q : ℝ) (K : N.Pages) : Prop :=
  ∀ e, (p.job N e).JetCert U q (fun i => K i (e i))

section
variable [Serre.Available.{0}]

/-- Radio operating at price d q, depth q⁻¹ × width. -/
def Audible (U : UFrame I) (q : ℝ) : Prop :=
  ∀ v : Viewport U, v.Macro → ∀ d : ℝ,
    ∃ Γ : Set (Set (Σ i, X i)), Γ.Countable ∧
      ∀ e, ∀ hv : (N.cap e).Valid U,
        Hears ((N.cap e).book hv v).book Γ
          ((p.lease N e).sky v q⁻¹) (fun _ => d)

def Cleared (U : UFrame I) (j : ℝ) : Prop :=
  ∀ e, ∃ hv : (N.cap e).Valid U, (p.lease N e).Cleared hv j

section
variable [Nonempty E] [U.CI]

private def cost (N : Notebook C X) (g : Gauge U) (d : ℝ) (a : Picks X) (i : I) (e : E) :=
  (N.cap (fun _ => e)).cost (.ofWidth U g.w g.pos) (fun _ => d) a i

variable {p N}

omit [Serre.Available] [Nonempty E] in
private lemma amounts (g : Gauge U) (d : ℝ) (a : Picks X) :
    ∀ᶠ i in U.f, ∀ e, cost N g d a i e = N.amount g a d i e := by
  filter_upwards [(Viewport.ofWidth U g.w g.pos).wide d] with i hi e
  exact congrArg (· / N.scale g i) (rk_sup_genTail_eq (a i) (N.cut i e) hi)

omit [Serre.Available] [Nonempty E] [U.CI] in
private lemma directed (q : ℝ) (g : Gauge U) :
    DirectedOn (· ≤ ·) (N.arrays U (p.tickets q g)) := by
  classical
  intro a ha b hb
  exact ⟨_, rolls.union (monotone_const ..) N.mass_pos ha hb,
    fun _ => Finset.subset_union_left, fun _ => Finset.subset_union_right⟩

private lemma reports {j q} (s : p.Cleared N U j) (hq : q ∈ Set.Ioo 0 j)
    (h : p.Audible N U q) (g : Gauge U) {d : ℝ} (hd : d ∈ Set.Ioc 0 1) :
    Reports U (fun a : N.arrays U (p.tickets q g) => cost N g d a)
      (fun _ => p.fee q d) := by
  let v := Viewport.ofWidth U g.w g.pos
  obtain ⟨Γ, hΓ, h⟩ := h v g.thick d
  refine reports_of_capture ⟨_,rolls.empty⟩ (directed q g) hΓ ⟨_,fun _ => le_rfl⟩ ?_
  intro e
  obtain ⟨hv,hs⟩ := s e
  have hj : d*q ∈ Set.Ioo 0 j :=
    ⟨mul_pos hd.1 hq.1,(mul_le_of_le_one_left hq.1.le hd.2).trans_lt hq.2⟩
  have paid := hs.paid v g.thick (inv_pos.mpr hq.1) hj
  have roof : roof U (p.tickets q g) = (p.lease N e).sky v q⁻¹ :=
    by unfold roof tickets; rw [Set.iUnion_const]; rfl
  have hr := roof.symm ▸ h e hv
  have form := paid.has
  have len := paid.len
  unfold Lease.HasBox at form
  unfold Lease.box at form len
  rw [← roof, mul_inv_cancel_right₀ hq.1.ne'] at form len
  rw [show p.fee q d = _ from len.symm]
  exact Capsule.capture (Shadows.const d) (monotone_const ..) hr form

lemma Cleared.profile {j q} (s : p.Cleared N U j) (hq : q ∈ Set.Ioo 0 j)
    (h : p.Audible N U q) :
    N.Profile (U := U) (p.tickets q) (p.fee q) where
  upper g d hd a ha ε hε := by
    apply U.eventually_forall.mpr
    intro e
    obtain ⟨r,hr,t⟩ := (reports s hq h g hd).converge ⟨a,ha⟩ e
    have t' := t.eventually (gt_mem_nhds (hr.2.trans_lt (lt_add_of_pos_right _ hε)))
    filter_upwards [t', amounts (N := N) g d a] with i hi eq
    exact (eq _).symm.trans_le (le_of_lt hi)
  sharp g ε hε := by
    obtain ⟨a,ha⟩ := (reports s hq h g ⟨one_pos, le_rfl⟩).uniform_gt
      fun _ => sub_lt_self _ hε
    refine ⟨a,a.2,?_⟩
    filter_upwards [ha, amounts (N := N) g 1 a] with i hi eq e
    exact (hi e).le.trans_eq (eq _)

end
end

variable {p N}

omit [GenericKit] in
lemma deriv_fee {q : ℝ} (c : Continuous p.r) (hq : 0 < q) :
    HasDerivAt (p.fee q) (p.r q) 1 := by
  have dh : HasDerivAt (fun x : ℝ => x*q) q 1 :=
    by simpa using (hasDerivAt_id' (1 : ℝ)).mul_const q
  have h := ((c.integral_hasStrictDerivAt 0 _).hasDerivAt.comp _ dh).const_mul q⁻¹
  simpa [mul_comm (p.r q), inv_mul_cancel_left₀ hq.ne'] using! h

variable [Nonempty E] {q : ℝ} {K : N.Pages}

lemma Cert.size (h : p.Cert N U q K) : N.Size U K (p.r q) := by
  intro ε hε
  apply U.eventually_forall.mpr
  intro e
  filter_upwards [Metric.tendsto_nhds.mp (h e).rank ε hε] with i hi
  exact (Real.dist_eq _ _ ▸ hi.le)

lemma Cert.covers (h : p.Cert N U q K) (hq : 0 < q) :
    N.Covers (U := U) (p.tickets q) K := by
  classical
  intro g a ha ε hε
  obtain ⟨n,k,ha⟩ := ha
  obtain ⟨b,hb,hb'⟩ := g.thick
  apply U.eventually_forall.mpr
  intro e
  have ct := (h e).captures (b * q⁻¹) (by positivity) (max k 1)
    (lt_max_of_lt_right zero_lt_one) (ε*q) (mul_pos hε hq)
  filter_upwards [ct,ha,hb'] with i hc ha hi
  let z := (a i).image (N.cut i (e i))
  have co : (p.job N e).Offers i (g.w i * q⁻¹) (max k 1) z := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨_,ha.1 y hy,rfl⟩
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le)
        (N.mass_pos i).le).trans (ha.2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (N.unit_pos i).le))
  specialize hc _ (mul_le_mul_of_nonneg_right hi (inv_pos.mpr hq).le) _ co
  rw [show q * (g.w i * q⁻¹) = g.w i by field_simp] at hc
  unfold PointJob.bid at hc
  unfold z at hc
  erw [Finset.sup_image] at hc
  apply (div_le_iff₀ (N.scale_pos g i)).mpr
  refine hc.trans_eq ?_
  change _ * N.unit i * _ = ε * (g.w i * N.unit i)
  field_simp
  ring

end Theme
end OAI.NumberTheory.Langlands.LatticeModifications.Stack
