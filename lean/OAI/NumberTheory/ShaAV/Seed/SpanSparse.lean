module

public import OAI.NumberTheory.ShaAV.Seed.SpanTube
public import OAI.NumberTheory.ShaAV.Mark.API
import OAI.NumberTheory.ShaAV.Seed.SecBasic
import OAI.NumberTheory.ShaAV.Seed.SpanEntropy

/-!
# Producing one tight section

Apply the entropy estimate with the local jet observations. This gives
a nonzero tight section; it works already in a smaller degree (provided
this degree is of order the target degree).
-/

public section

namespace SAV.Span

open OAI.NumberTheory.ShaFiniteness Real OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Module Filter

lemma eventually_primes {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∃ n : ℕ, ∀ p : Nat.Primes, n ≤ p.val → P p := by
  have h : {p | ¬ P p}.Finite := h
  obtain ⟨n,hn⟩ := (h.image (fun p => p.val)).bddAbove
  exact ⟨n+1,fun p hp => not_not.mp (fun bad =>
    Nat.not_succ_le_self n (hp.trans (hn ⟨p,bad,rfl⟩)))⟩

namespace Config

variable {X : AV} {F : Amb} {hF : X.Defined F} (c : Config hF)

private lemma center_rat (e : Pad c.p) (t : X) (ht : t = 0 ∨ t = c.τ) :
    X.Rat (c.K ⊔ padQ e) (c.T.ctr e - c.u + t) := by
  have le := c.le.trans (show c.K ≤ c.K ⊔ padQ e from le_sup_left)
  apply (hF.mono le).rat_add
  · exact (X.auto_defined_of_le hF le).mp
      (((c.T.defined_ctr e).mono le_sup_right).sub_twist (c.uDef.mono le_sup_left))
  · rcases ht with rfl | rfl
    · exact (hF.mono le).rat_zero
    · exact c.τRat.mono le_sup_left

variable [NNData] [X.Standard] [X.Algebraic]

lemma sparse [PlainAPI] [Mark.Lifting] [MetricKit]
    (hF : X.Defined F) {E : ℝ} (hE : 0 < E)
    (growth : ∀ d : ℕ, 0 < d →
      (d:ℝ)^X.g ≤ E * finrank ℂ (X.forms d) ∧
      (finrank ℂ (X.forms d) : ℝ) ≤ E * (d:ℝ)^X.g)
    (a : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n : ℕ, ∀ (c : Config hF) {d : ℕ}, n ≤ c.p.val →
      0 < d → d ≤ c.L → c.L ≤ a * d →
      ∃ f, f ≠ 0 ∧ c.Tight c.K d (B * c.L) f := by
  obtain ⟨P,hP,plain⟩ := PlainAPI.plain X
  obtain ⟨B,hB,cost⟩ := entropy_cost X.g (Nat.cast_nonneg X.e) hE (Nat.cast_nonneg a) hP.le
  obtain ⟨n,hn⟩ := eventually_primes (Mark.Lifting.observations X)
  refine ⟨B,hB,n,?_⟩
  intro c d hp hd hdL hLd
  -- Observations at the two tubes
  let t : Bool → X := fun b => if b then c.τ else 0
  choose ψ ψrat ψbound using fun (e : Pad c.p) (b : Bool) =>
    hn _ hp e _ (c.hK.mono le_sup_left) c.j d _
      (c.center_rat e (t b) (by cases b <;> simp [t]))
  let ι := Bool × Fin (c.j ^ X.g)
  let φ (e : Pad c.p) (i : ι) := ψ e i.1 i.2
  -- Budget for entropy
  obtain ⟨lo,hi⟩ := growth d hd
  have dpos : 0 < (d : ℝ) := by positivity
  have rank : 0 < finrank ℂ (X.forms d) :=
    Nat.cast_pos.mp (pos_of_mul_pos_right ((pow_pos dpos X.g).trans_le lo) hE.le)
  have budget :
      P * d + ((c.j : ℝ) * Fintype.card ι / finrank ℂ (X.forms d) + 1) * log c.p.val +
        log (finrank ℂ (X.forms d)) + 2 * adelicCost c.K ≤ B * c.L := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    unfold j
    push_cast
    exact cost (by exact_mod_cast hd) (by exact_mod_cast hdL) (by exact_mod_cast hLd)
      lo hi c.coupling c.log_le c.cost
  -- Apply entropy
  have span := (plain _ c.hK d).trans (X.sec_one d)
  obtain ⟨f,ne,cov,fin,arch,localBound⟩ := entropy rank
    (wf := fun e => X.meter 1 d (.fin e))
    (wi := fun e => X.meter 1 d (.inf e))
    (fun _ _ => (X.meter_pos ..).le) (fun _ _ => (X.meter_pos ..).le)
    span (fun _ hf => hf.cov) (fun _ hf _ => hf.fin) (fun _ hf => hf.arch) φ
    (fun e i f hf => ψrat e i.1 f (fun _ hg => hf _ (hg.mono le_sup_left)) i.2)
    (fun e i f hf => (ψbound e i.1 f hf).1 i.2)
    budget
  refine ⟨_, ne, c.tight_of_rep ⟨by rw [X.sec_one]; exact f.property, cov, ?_⟩ ?_⟩
  · rintro (e|e) x
    · exact arch e x
    · exact (fin e x).trans_eq exp_zero.symm
  · rintro e he x ⟨s,hs,hx⟩
    obtain ⟨b,rfl⟩ : ∃ b, s = t b := by rcases hs with rfl|rfl; exact ⟨false,rfl⟩; exact ⟨true,rfl⟩
    exact (ψbound e b f (fin e)).2 (fun i => localBound e (b,i) he) x hx

end Config
end SAV.Span
