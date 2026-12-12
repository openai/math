module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtAction
public import OAI.NumberTheory.Transcendence.MumfordTate.A.RoundSystem
public import OAI.NumberTheory.Transcendence.MumfordTate.A.RoundIntegral

/-! # Anchors

For any cell over ℚ in frames as specified, take the direct sum with
one dual Tate slot. Here we specialize Galois actions and comparison
denominators, checking in particular that the abstract "clearing"
criterion holds.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence

open MumfordTate Groups Deep Arith.Local

namespace MumfordTate.Round

/-- Integrality through precision r, transported to ℂ. -/
def jetRing (p : Nat.Primes) (ι : qbar →+* Qpbar p) (r : ℕ) : Subring ℂ :=
  (BD.jetInt p r).map (pEmbed p ι)

/-- Signed t for our Tate period. -/
def tHere (p : Nat.Primes) (ι : qbar →+* Qpbar p) : ℂ :=
  pEmbed p ι (-BD.t (tateCycloCp p ι))

lemma tHere_mem (p ι r) : tHere p ι ∈ jetRing p ι r :=
  ⟨_, neg_mem (BD.jetInt_t _), rfl⟩

variable {n : Type} [DecidableEq n] [Fintype n]

def JetDenom (X : Sys ⊥ n) (r D : ℕ) : Prop :=
  0 < D ∧ ∀ p ι a b, D * (X.pp p ι)⁻¹.val a b ∈ jetRing p ι r

private lemma rat_int (c : ℚ) (h : ∀ p : Nat.Primes, ‖(c : ℚ_[p])‖ ≤ 1) :
    ∃ z : ℤ, c = z := by
  have hd : c.den = 1 := by
    by_contra hn
    obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hn
    let : Fact p.Prime := ⟨hp⟩
    have hu : IsUnit (c.den : ℤ_[p]) := PadicInt.isUnit_den c (h ⟨p,hp⟩)
    have hm := hu.map PadicInt.toZMod
    rw [map_natCast, (ZMod.natCast_eq_zero_iff ..).mpr hpc] at hm
    exact hm.ne_zero rfl
  exact ⟨c.num, by simpa [hd] using c.mul_den_eq_num⟩

lemma JetDenom.clears {X : Sys ⊥ n} {e : n}
    (ht : X.TorsorComparison) (he : ∀ p ι, tau e (X.pp p ι)⁻¹ = tHere p ι)
    {r D : ℕ} (h : JetDenom X (r+1) D) :
    Clears X.group e X.P⁻¹ r D ((r+1).factorial ^ (r+1)) := by
  refine ⟨h.1, pow_pos (Nat.factorial_pos _) _, fun c hc => rat_int _ (fun p => ?_)⟩
  let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have hm := ht.pp_mem p ι
  rw [ht.generic_qbar, Set.mem_ofPred] at hm
  specialize hc (X.pp p ι)⁻¹ (by
    simpa using X.group.inv_mem (X.mt_le_group _ hm)) _ (h.2 p ι)
  have hh : (c : ℂ) * (pEmbed p ι (BD.t (tateCycloCp p ι))) ^ r ∈ jetRing p ι (r+1) := by
    rw [he, tHere, map_neg] at hc
    simpa [← mul_pow, mul_assoc] using mul_mem hc (pow_mem (neg_mem (one_mem _)) r)
  push_cast
  apply BD.jetInt_denom (Nat.lt_succ_self r) (tateCycloCp p ι)
  obtain ⟨b,hb,hb'⟩ := hh
  rwa [show (c : ℚ_[p]) • (BD.t (tateCycloCp p ι) ^ r) = b by
    apply (pEmbed p ι).injective
    simpa [Algebra.smul_def] using hb'.symm]

end MumfordTate.Round

namespace Cell.Frames

open MumfordTate.Round

variable {X : Cell (SchFT ℚ)} {i : ℤ} {n : Type} [Fintype n] [DecidableEq n]
    (f : X.Frames (algebraMap ℚ ℂ) i n) (pp : PP)

/-- System used as anchor. -/
def anchor : Sys ⊥ (n ⊕ Unit) :=
  (f.sys pp ⊥).sum tateSys.dual

lemma dualTate_pos : PositiveTate tateSys.dual RI.hod :=
  positiveTate_dual tateSys_tateAction

lemma anchor_P :
    (f.anchor pp).P = glSum (f.period, tateSys.P⁻¹) := by
  rw [anchor, RSys.sum_P, RSys.dual_P, glDual_unit]
  rfl

lemma anchor_pp (p ι) :
    ((f.anchor pp).pp p ι)⁻¹ =
      glSum (GeneralLinearGroup.map (pEmbed p ι) (f.pPeriod pp p ι)⁻¹,
        tateSys.pp p ι) := by
  rw [anchor, RSys.sum_pp, RSys.dual_pp, glDual_unit, map_inv, sys_pp, ← map_inv]
  exact congrArg glSum (Prod.ext rfl (inv_inv _))

lemma anchor_tHere (p ι) :
    tau (.inr ()) ((f.anchor pp).pp p ι)⁻¹ = tHere p ι := by
  rw [anchor_pp]
  exact tateSys_pp_apply ..

lemma anchor_realizes [EtActionFacts] (hb : X.IntegralBasis _ _ f.b)
    (K : IntermediateField ℚ ℂ) (p : Nat.Primes) (σ : GK K) :
    ((f.anchor pp).base bot_le).rho p σ = realize (X.etPlus K f.b) p σ := by
  rw [anchor, RSys.base_rho, RSys.sum_rho, RSys.dual_rho,
    realize_etPlus, realize_etAction _ _ _ hb, sys_rho]
  · congr 1
    refine Prod.ext rfl (congrArg glDual ?_)
    ext
    rw [tateSys_rho_apply, realize_tateAction_val]
    rfl
  · exact fun _ => qbar.algebraMap_mem _
  · exact fun _ => K.algebraMap_mem _

lemma anchor_prepared [EtActionFacts] (hb : X.IntegralBasis _ _ f.b)
    (hc : (f.anchor pp).ComparisonResults)
    {W : ℕ} (hw : HodgeBounds (f.anchor pp) W) :
    Prepared (f.anchor pp) (X.etPlus ⊥ f.b) (.inr ()) W := by
  refine ⟨hc,fun p σ => ?_, tate_sum _ _, tau_sum_hodge _ dualTate_pos,
    tau_sum_inverse_ne _ _, hw⟩
  rw [← anchor_realizes _ pp hb]
  rw [RSys.base_rho]
  rfl

lemma anchor_jetDenom [ArtinKit] [Geo.DRComparison] [pp.Basic]
    (hb : X.IntegralBasis _ _ f.b)
    {r : ℕ} (D : n → ℕ)
    (hD : ∀ j, D j ≠ 0 ∧ pp.IsDenom (f.d j) r (D j)) :
    JetDenom (f.anchor pp) r (∏ j, D j) := by
  refine ⟨Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (hD i).1, ?_⟩
  intro p ι a b
  rw [anchor_pp, glSum_val]
  cases a <;> cases b
  · rename_i k j
    rw [fromBlocks_apply₁₁]
    obtain ⟨m,em⟩ := Finset.dvd_prod_of_mem D (Finset.mem_univ j)
    rw [em, Nat.cast_mul, mul_comm _ (m : ℂ), mul_assoc]
    refine mul_mem (natCast_mem _ _) ?_
    exact ⟨_, f.pPeriod_denom hb (hD j).2 p ι k,
      by rw [nsmul_eq_mul, map_mul, map_natCast]; rfl⟩
  · simp
  · simp
  · rw [fromBlocks_apply₂₂, tateSys_pp_apply]
    exact mul_mem (natCast_mem _ _) (tHere_mem p ι r)

end Cell.Frames
end OAI.NumberTheory.Transcendence
