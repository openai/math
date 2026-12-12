module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.RepairCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ListPrices
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ListBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SparsePerturbation

/-!
# The tiny factor and LoopPrice
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

namespace Repair
open ThetaGates
open scoped BigOperators

variable [InterpolationSystem] [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] {n : ℕ} {D : ℝ}
  {l : Level}

local notation "page(" A ")" => Dome F.C F.Bin (F.page n A)
open Metric

omit [InterpolationSystem] [Digit] in
open scoped Matrix.Norms.Elementwise in
lemma ripple (e : Bit ≃ Bool)
    {C : ℝ} (hC : 0 < C)
    {g : ℂ → Mat Bool}
    (holo : DifferentiableOn ℂ g (ball 0 C⁻¹))
    (zero : g 0 = 1)
    (det : ∀ z ∈ ball 0 C⁻¹, (g z).det = 1)
    (bound : ∀ z ∈ ball 0 C⁻¹, ∀ i j, ‖g z i j‖ ≤ C) :
    ∃ G : ℂ → ComplexGL Bit, Ripple C⁻¹ (4*C) G ∧ ∀ z ∈ ball 0 C⁻¹,
      (G z).val = (g z).submatrix e e := by
  let G z := unitOrOne ((g z).submatrix e e)
  have v z (hz : z ∈ ball 0 C⁻¹) : (G z).val = (g z).submatrix e e := by
    apply shroud_val
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_submatrix_equiv_self,det z hz]
    exact isUnit_one
  refine ⟨G,⟨?_,?_,?_,.inl ?_⟩,v⟩
  · have d : DifferentiableOn ℂ (fun z => (g z).submatrix e e) (ball 0 C⁻¹) := by
      apply differentiableOn_pi.mpr
      intro i
      apply differentiableOn_pi.mpr
      intro j
      simp only [Matrix.submatrix_apply]
      fun_prop
    exact d.congr v
  · intro z h
    rw [v z h,Matrix.det_submatrix_equiv_self,det z h]
  · apply Units.ext
    rw [v _ (mem_ball_self (inv_pos.mpr hC)),zero]
    simp
  · intro z h
    rw [v z h, Matrix.l2_opNorm_submatrix_equiv]
    refine (Matrix.l2_opNorm_le_of_entry _ (bound z h)).trans ?_
    norm_num

lemma tiny {r C K T : ℝ} (hC : 0 < C) (hk : T ≤ 2 * F.k)
    (w : Notes r 2 C⁻¹ (4*C) K T n l.A 1 (F.flask n l.F (-D) 0))
    {g : l.A → ℂ → Mat Bool}
    (holo : ∀ p, DifferentiableOn ℂ (g p) (ball 0 C⁻¹))
    (zero : ∀ p, g p 0 = 1)
    (det : ∀ p z, z ∈ ball 0 C⁻¹ → (g p z).det = 1)
    (bound : ∀ p z, z ∈ ball 0 C⁻¹ → ∀ i j, ‖g p z i j‖ ≤ C)
    (δ : l.F → ℂ) (small : ∀ f, ‖δ f‖ ≤ holeRadius 2 F.k) :
    Toll l F n D (fun f => ctrl fun p => g p (δ f)) (K * Real.exp (-r * 2)) := by
  let e : Bit ≃ Bool := Fintype.equivOfCardEq (by simp [Bit])
  let e' := (Equiv.refl l.A).prodCongr e
  choose G h v using fun p => ripple e hC (holo p) (zero p) (det p) (bound p)
  have s f := (small f).trans (le_mul_of_one_le_left (Real.exp_pos _).le F.k_one)
  obtain ⟨rad,paid⟩ := w.band 2 le_rfl hk (fun _ => G) (fun _ => h)
    (fun i => δ (letter i).2) (fun _ => s _)
  have p := paid.redirect e'
  rw [quantumWire, F.map_flask] at p
  refine Cost.of (p := fun f => wire e' (block fun p => G p (δ f))) ?_ ((paid_site ..).mp p)
  intro f
  have m : δ f ∈ ball 0 C⁻¹ := mem_ball_zero_iff.mpr ((s f).trans_lt rad)
  beta_reduce
  ext ⟨_,_⟩ ⟨_,_⟩
  rw [wire_apply,block_apply,v _ _ m,ctrl_apply]
  simp [e']

end Repair

open Repair ThetaGates

theorem loopPrice : LoopPrice := by
  have := drip
  constructor
  · intro _ _ _ _ _ _ _ _ _ h
    exact ⟨prices _ _ _ _ h, switch _ _ _ _ (prices _ _ _ _ h)⟩
  intro C hC
  have hc := one_pos.trans_le hC
  obtain ⟨a,K,T,_,_,w⟩ := melodies.decay 1 (show (0:ℝ) < 2 by norm_num) (inv_pos.mpr hc)
    (show 1 ≤ 4*C by linarith)
  let E := max 32 (K * Real.exp (-a * 2))
  have h32 : 32 ≤ E := le_max_left ..
  refine ⟨E, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (T/2)] with k hk l _ _ F _ _ _ n D hD eq r
  subst k
  have p := prices F n D l hD
  have hE : 0 ≤ E := (by norm_num : (0:ℝ) ≤ 32).trans h32
  rw [and_iff_left_of_imp]
  · intro g hr u h
    have hr0 := zero_le_one.trans hr
    have z := mul_le_mul_of_nonneg_right h32 hr0
    cases h with
    | hot _ b => exact (hot _ _ _ _ hr0 (Pi.isUnit_iff.mp u 0) b).raise (by linarith only [z,hr0])
    | diag d ne b => exact (p.test hr (d := d) ⟨ne,b,u⟩).2.raise z
    | shear _ _ ne _ _ c b => exact (p.shear ne hr b _ c).done.raise z
    | anarch _ b h => exact (anarch _ _ _ _ hD hr0 u b h).raise (by linarith only [z,hr0])
    | tiny _ hol zero d b _ s =>
      have t : DigitWindows 0 (F.flask n l.F (-D) 0) :=
        .bulb (F.warm_page ..) (neg_nonpos.mpr hD) le_rfl
      exact (tiny hc (by linarith only [hk])
        (w F n l.A (by simp) (by simp) t) hol zero d b _ s).raise
          ((le_max_right ..).trans (le_mul_of_one_le_right hE hr))
  · rintro w g _ ⟨hr,u,L,len,v,rfl⟩
    exact ((Toll.prod L (fun _ h => w _ hr (v _ h).1 (v _ h).2)).raise
      (mul_le_mul_of_nonneg_right len (mul_nonneg hE (zero_le_one.trans hr)))).gap u

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
