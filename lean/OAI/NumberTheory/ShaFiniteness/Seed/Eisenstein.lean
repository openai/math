module

public import OAI.NumberTheory.ShaFiniteness.Seed.Prescribe
public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.ShaFiniteness.Section.Operations
import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
# Forcing a large orbit

An Eisenstein prescription at one more finite place makes the divisor
irreducible. This avoids a Frobenius count over the residue field.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

open Classical

variable {E : Geo} {q : Nat.Primes} {K : Amb} {J : ℕ}

/-- Every finite suborbit of roots is large. -/
def Bulk (E : Geo) (K : Amb) (J : ℕ) (f : Pt → ℂ) : Prop :=
  ∀ Z : Finset Pt, Z.Nonempty → (∀ P ∈ Z, f P = 0) →
    (∀ g : AutC, Fixes g K → ∀ P ∈ Z, E.auto g P ∈ Z) → J ≤ Z.card

private lemma param_prod_mem (Z : Finset Pt)
    (h : ∀ g : AutC, Fixes g K → ∀ P ∈ Z, E.auto g P ∈ Z) :
    (∏ P ∈ Z, E.param P) ∈ K := by
  refine mem_iff_fixed.mpr (fun g hg => ?_)
  rw [map_prod]
  refine Finset.prod_nbij' (E.auto g) (E.auto g⁻¹) (h g hg) (h _ hg.inv)
    (fun _ _ => by rw [E.auto_inv,AddEquiv.symm_apply_apply])
    (fun _ _ => by rw [E.auto_inv,AddEquiv.apply_symm_apply]) ?_
  intro P _
  simp [Model.param]

private lemma bulk_radius (e : Pad q) {r : ℝ} (rpos : 0 < r) (rlt : r < 1)
    (hr : ∀ x : K, ‖e x‖ < 1 → ‖e x‖ ≤ r) (f : Pt → ℂ)
    (h : ∀ P, f P = 0 → E.rho (.fin e) P ^ J = r) :
    Bulk E K J f := by
  intro Z hne hz hinv
  let x : K := ⟨_,param_prod_mem Z hinv⟩
  have he : ‖e x‖ ^ J = r ^ Z.card := by
    change (World.fin e).v (∏ P ∈ Z, E.param P) ^ J = _
    rw [map_prod,← Finset.prod_pow,← Finset.prod_const]
    refine Finset.prod_congr rfl (fun P hp => ?_)
    have hv := h P (hz P hp)
    have hv' : E.rho (.fin e) P < 1 :=
      lt_of_not_ge (fun hn => rlt.not_ge ((one_le_pow₀ hn).trans_eq hv))
    rwa [E.v_param _ hv']
  have hx : ‖e x‖ < 1 :=
    lt_of_not_ge (fun hn => ((one_le_pow₀ hn).trans_eq he).not_gt
      (pow_lt_one₀ rpos.le rlt (Finset.card_pos.mpr hne).ne'))
  by_contra! hn
  exact (pow_lt_pow_right_of_lt_one₀ rpos rlt hn).not_ge
    (he ▸ pow_le_pow_left₀ (norm_nonneg _) (hr x hx) J)

lemma force_bulk [Pads] [NumberField K]
    (hp : E.Good q) (hJ : Even J) {H : ℝ} {B : Set (Pt → ℂ)}
    (hb : ∀ b ∈ B, Cheap E K J H b)
    (e : Pad q) :
    CanForce E K J B e (Bulk E K J) := by
  obtain ⟨z,hz,hz',hr⟩ := Pads.uniformizer K e
  obtain ⟨x,hx,hxK,hxfee⟩ := exists_xS_even E hJ K
  let w := World.fin e
  let F := feeS E 1 J w
  let a := sigmaS ^ J
  let b := (z:ℂ) • x
  have ha (P) : F a P = E.delta w P ^ J := feeS_sigmaS_pow ..
  have da (P) : E.delta w P ≤ 1 := by
    rw [E.delta_good e hp]
    exact E.rho_le_one ..
  have hb' (P) : F b P = ‖e z‖ * F x P := feeS_smul ..
  have hsmall (P) : F b P ≤ ‖e z‖ :=
    (hb' P).trans_le (mul_le_of_le_one_right hz.le (hxfee _ hp e P).1)
  refine ⟨a - b,
    Submodule.sub_mem _ (Sects_sigmaS_pow ..) (Submodule.smul_mem _ _ hx),
    Covariant.mono (Covariant.sub (Covariant.pow (covariant_sigmaS E K) _)
      (Covariant.smul hxK z.property)) le_sup_left, ?_, ?_⟩
  · intro P
    exact (feeS_ultra E 1 J w a b P).2.2.trans (max_le
      ((ha P).trans_le (pow_le_one₀ (E.delta_nonneg ..) (da P))) ((hsmall P).trans hz'.le))
  intro f _ _ hn
  refine bulk_radius e hz hz' hr f (fun P hp0 => ?_)
  have hq : rad q ≤ ‖e z‖ := by
    have he : ‖e (((q.val:K):ℂ))‖ = rad q := by
      change ‖e (K.val (q.val:K))‖ = _
      rw [map_natCast]
      exact World.v_p e
    exact he.symm.trans_le (hr _ (he.trans_lt (rad_lt q)))
  have hpow : rad q ^ 3 < rad q := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_left (rad_pos q) ((rad_sq q).trans (rad_lt q))
  have ht : F (a-b) P < ‖e z‖ :=
    (feeS_ultra E 1 J w f (a-b) P).2.1.trans_lt (max_lt
      (((feeS_eq_zero ..).mpr hp0).trans_lt hz)
      (((hn.uniform hb P).trans_lt hpow).trans_le hq))
  obtain ⟨hma,hmb,-⟩ := feeS_ultra E 1 J w a b P
  have hm : F a P ≤ ‖e z‖ := hma.trans (max_le (hsmall _) ht.le)
  have hd : E.delta w P < 1 :=
    lt_of_not_ge (fun h => ((ha P).symm.trans_le hm).not_gt (hz'.trans_le (one_le_pow₀ h)))
  have hbe : F b P = ‖e z‖ :=
    (hb' P).trans (by rw [show F x P = 1 from (hxfee _ hp e P).2 hd, mul_one])
  rw [← E.delta_good e hp, ← ha P]
  exact hm.antisymm ((le_max_iff.mp (hbe.symm.trans_le hmb)).resolve_right ht.not_ge)

end Seed
end OAI.NumberTheory.ShaFiniteness
