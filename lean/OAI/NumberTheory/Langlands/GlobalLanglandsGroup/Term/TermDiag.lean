module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.Terms
public import OAI.NumberTheory.Langlands.BZ.LengthTheory
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.AutoApprox
public import OAI.NumberTheory.Langlands.Flath
public import OAI.Analysis.Langlands.PontryaginAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermPeriod
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermFinite
import OAI.GroupTheory.Langlands.RealCharacter
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Diagonalize block scalings

Starting with a nonzero invariant distribution, arrange that it is
eigen under suffix scalings by ideles. Do one suffix at a time. After
diagonalization for uniformizer scaling at a single finite place, a
norm twist makes the scalar coefficient functions periodic for that
scaling (as well as rational scalings). Average with a suitable
character using the resulting compact quotient.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Analysis.Langlands GroupTheory.Langlands MeasureTheory.Langlands

open Filter _root_.MeasureTheory MGL _root_.Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

variable [NeZero n] [HaveAutoGrowth]
  {S : Set (ι → Bool)} {r : ι → Bool}

lemma extend_state (pd : PontryaginAPI.{0, 0})
    (hu : π.Unitary) (h : State π s S L) (hne : L ≠ 0)
    (u : Idele F) (ht : 0 < (Idele.time F u).toAdd)
    (a : ℂ) (ha : ∀ v, L (π.aρ (suffix s r u) v) = a * L v) :
    ∃ L', State π s (insert r S) L' ∧ L' ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! e
    exact hne (LinearMap.ext e)
  have ha0 : a ≠ 0 := by
    have he := ha (π.aρ (suffix s r u)⁻¹ w)
    rw [← π.aρ_mul, mul_inv_cancel, π.aρ_one] at he
    intro hz
    rw [hz, zero_mul] at he
    exact hw he
  let b := Complex.log (a⁻¹) / (Idele.time F u).toAdd
  let c : Idele F →ₜ* ℂ :=
    { toFun := fun x => Complex.exp (b * (Idele.time F x).toAdd)
      map_one' := by simp
      map_mul' := by intros; simp [mul_add, Complex.exp_add]
      continuous_toFun := by fun_prop }
  have cu : c u = a⁻¹ := by
    have h0 : ((Idele.time F u).toAdd : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    exact (congrArg Complex.exp (div_mul_cancel₀ _ h0)).trans
      (Complex.exp_log (inv_ne_zero ha0))
  let f v x := c x * L (π.aρ (suffix s r x) v)
  have cf v : Continuous (f v) :=
    c.continuous.mul ((h.inv.continuous v).comp (continuous_suffix s r))
  let Γ : Subgroup (Idele F) :=
    { carrier := {y | ∀ v x, f v (y * x) = f v x}
      one_mem' := by intro v x; rw [one_mul]
      mul_mem' := fun {y z} hy hz v x => by rw [mul_assoc, hy v, hz v]
      inv_mem' := fun {y} hy v x => by rw [← hy v (y⁻¹ * x), mul_inv_cancel_left] }
  have hc : IsClosed (Γ : Set (Idele F)) := by
    change IsClosed {y | ∀ v x, f v (y * x) = f v x}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun x =>
      isClosed_eq ((cf v).comp (continuous_id'.mul continuous_const)) continuous_const
  have hr x : Idele.principal F x ∈ Γ := by
    have e : c (Idele.principal F x) = 1 := by
      change Complex.exp (b * (Idele.time F (Idele.principal F x)).toAdd) = 1
      simp
    intro v y
    unfold f
    rw [map_mul, map_mul, π.aρ_mul, h.inv.principal, e, one_mul]
  have hzu : u ∈ Γ := by
    intro v y
    unfold f
    rw [map_mul, map_mul, π.aρ_mul, ha, cu, mul_assoc, mul_left_comm (c y), inv_mul_cancel_left₀ ha0]
  have hp v : LeftPeriodic Γ (f v) := fun _ hg => hg v
  have hw1 : f w 1 ≠ 0 := by simpa [f, π.aρ_one]
  obtain ⟨μ, hμ, χ, hχ, hn⟩ := period_detection pd Γ hc hr hzu ht (cf w) (hp w) hw1
  have e v x : (χ * c) x * L (π.aρ (suffix s r x) v) = f v x * χ x := by
    change χ x * c x * _ = _
    rw [mul_assoc, mul_comm (χ x)]
  obtain ⟨L', h', he⟩ := h.project hu hμ (r := r) (χ * c) (by
    intro v y hy x
    beta_reduce
    rw [e, e, hp v y hy, hχ y hy])
  refine ⟨L', h', fun hz => hn ?_⟩
  have he' := he w
  simp only [e] at he'
  rw [← he', hz]
  rfl

omit [NeZero n] [HaveAutoGrowth] in
lemma State.all_exp (h : State π s {r | Monotone r} L) : ∃ z, Exponents π s L z := by
  have e i : ∃ z : ℂ, ∀ t v, L (π.aρ (s.block (Pi.mulSingle i (split _ F t))) v) =
      Complex.exp (z * (t.toAdd : ℝ)) * L v := by
    obtain ⟨χ, hχ⟩ := h.eigen (fun j => decide (i ≤ j)) (by
      change Monotone _
      intro a b hab
      beta_reduce
      by_cases e : i ≤ a
      · simp [e, e.trans hab]
      · rw [decide_eq_false e]; exact bot_le)
    obtain ⟨ψ, hψ⟩ := h.eigen (fun j => decide (i < j)) (by
      change Monotone _
      intro a b hab
      beta_reduce
      by_cases e : i < a
      · simp [e, e.trans_le hab]
      · rw [decide_eq_false e]; exact bot_le)
    let c := splitUnit (s.size i) F
    let f (t : ℝ) := χ (c (.ofAdd t)) * ψ ((c (.ofAdd t))⁻¹)
    obtain ⟨z, hz⟩ := real_character f (by unfold f; fun_prop) (by simp [f]) (by
      intro x y
      dsimp only [f]
      rw [ofAdd_add, map_mul, mul_inv, map_mul, map_mul]
      ring)
    refine ⟨z, fun t v => ?_⟩
    change L (π.aρ (insertBlock s i (scalar _ (c t))) v) = _
    rw [← hz, suffix_singleBlock, π.aρ_mul, hχ, hψ, ← mul_assoc]
    rfl
  choose z hz using e
  exact ⟨z, hz⟩

public theorem haveDiagonalize [HaveAutoApprox] [HasFlath] [HasNonarchAdmissibility]
    (pd : PontryaginAPI.{0, 0}) (len : BZ.AllLengthTheory)
    (σ : HilbDual G) : Diagonalize σ := by
  intro ι _ _ s _ L hL hn
  obtain ⟨v⟩ : Nonempty (FinPlace F) := inferInstance
  let x := uniformizer v.Comp
  have ht : 0 < (Idele.time F (Idele.single v x)).toAdd := by
    rw [Idele.time_single, localTime_apply, coe_modulus_uniformizer, Real.log_inv, neg_neg]
    exact Real.log_pos (by exact_mod_cast one_lt_resCard _)
  have e (S : Set (ι → Bool)) (hS : ∀ r ∈ S, Monotone r) :
      ∃ L', State σ.rep s S L' ∧ L' ≠ 0 := by
    induction S, S.toFinite using Set.Finite.induction_on with
    | empty => exact ⟨L, ⟨hL, fun _ h => h.elim⟩, hn⟩
    | @insert r S _ _ ih =>
      obtain ⟨L', h', hn'⟩ := ih (fun _ h => hS _ (Set.mem_insert_of_mem _ h))
      have := len v.Comp
      obtain ⟨L'', h'', hn'', a, ha⟩ :=
        uniform_eigen v x h' hn' r (hS r (Set.mem_insert _ _))
      exact extend_state pd σ.unitary h'' hn'' _ ht a ha
  obtain ⟨L', h', hn'⟩ := e {r | Monotone r} (fun _ h => h)
  obtain ⟨z, hz⟩ := h'.all_exp
  exact ⟨L', z, h'.inv, hn', hz⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
