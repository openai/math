module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fee
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionParticipation

/-!
# Transfer fees (§F interface)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Bill

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

open Sun Rotor
open scoped Kronecker

section
variable [AmbientSpace.AmbientFacts] [CoreFacts]
  {K : NNReal} {f : (n : ℕ) → A (box ι n) → ℝ} (hf : ∀ n, Fee K (f n)) {b : ℝ}
include hf
omit [DecidableEq ι]

lemma margin {x y : StateSpace A t ι} {z} (hz : Forms y z) {ε : ℝ}
    (h : ∀ᶠ n in atTop, f n (z n) ≤ b + ε/2) (d : K * dist x y < ε/2) :
    ∀ᶠ n in atTop, f n (x.rho n) ≤ b + ε := by
  have e : Tendsto (fun n => (K:ℝ) * dist (x.rho n) (z n)) atTop (𝓝 (K * dist x y)) := by
    simpa only [AmbientSpace.dist_embed,dist_val] using ((tendsto_rho x).dist hz).const_mul (K:ℝ)
  filter_upwards [h,e.eventually_lt_const d] with n p q
  have := (Real.sub_le_dist _ _).trans ((hf n).lip.dist_le_mul (x.rho n) (z n))
  linarith only [p,q,this]

lemma closed :
    IsClosed {x : StateSpace A t ι | ∀ ε > 0, ∀ᶠ n in atTop, f n (x.rho n) ≤ b + ε} := by
  refine isClosed_of_closure_subset (fun x hx ε he => ?_)
  obtain ⟨y,d,h⟩ := mem_closure_iff.mp hx {y | K * dist x y < ε/2}
    (isOpen_lt (by fun_prop) continuous_const) (by simpa)
  exact margin hf (tendsto_rho y) (h _ (half_pos he)) d

lemma convex :
    Geoconvex {x : StateSpace A t ι | ∀ ε > 0, ∀ᶠ n in atTop, f n (x.rho n) ≤ b + ε} := by
  intro x p y q s ε he
  have z : Forms (chord x y s) (fun n => chord (x.rho n) (y.rho n) s) := by
    -- PeriodBounds.StateSpace.Beta.PricingProof
    rw [Forms, isometry_val.map_chord]
    exact (tendsto_chord (tendsto_rho x) (tendsto_rho y) tendsto_const_nhds).congr
        (fun _ => ((AmbientSpace.isometry_embed _).map_chord ..).symm)
  refine margin hf z ?_ (by simpa)
  filter_upwards [p _ (half_pos he), q _ (half_pos he)] with n p q
  exact (hf n).convex _ p q s

end

variable [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
    [CoreFacts] [TensorFacts] [WarmFacts] [ActionFacts] [AmbientSpace.FoldBaseFacts]
    [FoldFacts] [Rotation] [PoolPass]

lemma fee_prefixProject {h : Matrix ι ι ℝ} (hh : |h.det| = 1)
      {r : Lights ι} (hr : NaturalPrefixActions r) {R : ℕ} {v : A (innerLabels ι R)}
      (hv : Heats t v) {K : NNReal} {f : (n : ℕ) → A (box ι n) → ℝ}
      (hf : ∀ n, Fee K (f n)) {b : ℝ} (hs : StableFee K t r h v f b) :
    ∀ ε > 0, ∀ᶠ n in atTop, f n (((bulb t r v).act h).rho n) ≤ b + ε := by
  let s := {x : StateSpace A t ι | ∀ ε > 0, ∀ᶠ n in atTop, f n (x.rho n) ≤ b + ε}
  change bulb t r v ∈ act h ⁻¹' s
  have i : Isometry (act h : StateSpace A t ι → _) :=
    isometry_act (abs_ne_zero.mp (hh ▸ one_ne_zero))
  have cs : Geoconvex s := convex hf
  have c : IsClosed s := closed hf
  have cs' : Geoconvex (act h ⁻¹' s) := by
    intro x p y q u
    rw [Set.mem_preimage, i.map_chord]
    exact cs (show x.act h ∈ s from p) (show y.act h ∈ s from q) u
  refine carries hr (c.preimage i.continuous) cs' ?_ (.inl rfl)
  intro j g hg ε he
  obtain ⟨p,batch,good⟩ := hs j g hg
  let G := (1 : Matrix (StateBlocks j) (StateBlocks j) ℝ) ⊗ₖ h
  have d : |G.det| = 1 := by rw [Matrix.det_kronecker]; simp [abs_pow,hh]
  have d' : |(G * g).det| = 1 := by simp [abs_mul,d,ray_det hr hg]
  have Q := spin_limit hv d' batch
  rw [spin_mul _ (abs_ne_zero.mp (d ▸ one_ne_zero)) (ray_nz hr hg),
      spin_repeated _ _ hh] at Q
  refine margin hf Q ?_ (by simpa)
  filter_upwards [good _ (half_pos he)] with n hn
  exact PoolPass.pass_fee t.u (p n) (rawPile t v j n)
    (fun z => f n ((radial n).fold 0 j z)) K hn

end Bill

theorem FeeLaw.of_prerequisites [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
    [CoreFacts] [TensorFacts] [WarmFacts] [ActionFacts] [AmbientSpace.FoldBaseFacts]
    [FoldFacts] [Rotation] [PoolPass] : FeeLaw where
  fee_prefixProject := Bill.fee_prefixProject

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
