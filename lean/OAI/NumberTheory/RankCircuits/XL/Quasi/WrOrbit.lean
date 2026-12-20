module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Wronskian

/-!
# Wronskian order bound via slash orbit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex ModularForm Derivative
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Module

namespace Wr
open ModularGroup

variable {V : Submodule ℂ (ℍ → ℂ)} {n : ℕ}

def Stable (V : Submodule ℂ (ℍ → ℂ)) : Prop :=
  ∀ γ : SL(2, ℤ), ∀ f ∈ V, f ∣[(0:ℤ)] γ ∈ V

/-- Total Wronskian weight. -/
def total (n : ℕ) : ℤ := ∑ i : Fin n, weight i

private lemma scale_prod (n : ℕ) (a : ℂ) (ha : a ≠ 0) :
    ∏ i : Fin n, a ^ (-weight i) = a ^ (-total n) := by
  unfold total
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, ih, Finset.sum_insert hi,
      neg_add, zpow_add₀ ha]

lemma slash_scalar (hV : Space V) (hs : Stable V) (f : Fin n → V)
    (hf : Submodule.span ℂ (Set.range f) = ⊤)
    (γ : SL(2,ℤ)) :
    ∃ c : ℂ, (rows f).det ∣[total n] γ = c • (rows f).det := by
  let g (j) : V := ⟨_, hs γ _ (f j).property⟩
  choose a ha using (fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (show g j ∈ Submodule.span ℂ (Set.range f) by rw [hf]; trivial))
  let A := Matrix.of fun i j => a j i
  refine ⟨A.det, ?_⟩
  funext z
  let B (z) := (rows f).map (fun r => r z)
  have hdet (z) : (rows f).det z = (B z).det :=
    (Pi.evalRingHom (fun _ : ℍ => ℂ) z).map_det _
  have entry (i j) : (B z * A) i j = jet i.val (g j) z := by
    have h := congrFun (congrArg (hV.jetLin i.val) (ha j)) z
    rw [map_sum, Finset.sum_apply] at h
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, mul_comm]
    rfl
  let v (i : Fin n) := (denom γ z)^(-weight i)
  have mat : Matrix.of (fun i j => v i * B (γ • z) i j) = B z * A := by
    ext i j
    rw [entry]
    change v i * _ = jet i (↑(f j) ∣[(0:ℤ)] γ) z
    rw [← jet_slash (hV (f j)), SL_slash_apply, mul_comm]
    rfl
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, hdet, hdet z,
    mul_comm A.det, ← Matrix.det_mul, ← mat, Matrix.det_mul_column, mul_comm]
  unfold v
  rw [scale_prod n _ (denom_ne_zero _ _)]

private lemma twelfth (k : ℤ) (f : ℍ → ℂ) (hne : f ≠ 0)
    (h : ∀ γ : SL(2,ℤ), ∃ c : ℂ, f ∣[k] γ = c • f) (γ : SL(2,ℤ)) :
    (f^12) ∣[k*12] γ = f^12 := by
  have fin (g : SL(2,ℤ)) (hg : g^12 = 1) : (f^12) ∣[k*12] g = f^12 := by
    obtain ⟨c,hc⟩ := h g
    have pow (n : ℕ) : f ∣[k] (g^n) = c^n • f := by
      induction n with
      | zero => rw [pow_zero, SlashAction.slash_one, pow_zero, one_smul]
      | succ n ih =>
          rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hc, pow_succ, mul_smul]
    have c12 : c^12 = 1 := smul_left_injective ℂ hne (by
      dsimp; rw [← pow, hg, SlashAction.slash_one, one_smul])
    have slash : (f^12) ∣[k*12] g = (f ∣[k] g)^12 := by
      ext z
      rw [SL_slash_apply, Pi.pow_apply, ← neg_mul, zpow_mul, Pi.pow_apply,
        SL_slash_apply, mul_pow]
      rw [show (12:ℤ) = (12:ℕ) from rfl, zpow_natCast]
    rw [slash, hc, smul_pow, c12, one_smul]
  have hS := fin S (by rw [show 12=4*3 from rfl, pow_mul,
    show S^4=1 by decide +kernel, one_pow])
  have hST := fin (S*T) (by rw [show 12=6*2 from rfl, pow_mul,
    show (S*T)^6=1 by decide +kernel, one_pow])
  rw [SlashAction.slash_mul, hS] at hST
  have hγ : γ ∈ Subgroup.closure {S,T} := by rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hγ using Subgroup.closure_induction with
  | mem x hx => rcases Set.mem_insert_iff.mp hx with rfl|(_ : x = T); exact hS; subst x; exact hST
  | one => rw [SlashAction.slash_one]
  | mul x y _ _ hx hy => rw [SlashAction.slash_mul, hx, hy]
  | inv x _ hx =>
      calc
        _ = ((f^12) ∣[k*12] x) ∣[k*12] x⁻¹ := by rw [hx]
        _ = _ := by rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

lemma total_bound (n : ℕ) : total n ≤ (2*n^2 : ℤ) := by
  calc
    _ ≤ ∑ _ : Fin n, (2*n : ℤ) := by
      exact Finset.sum_le_sum fun i _ => by unfold weight; omega
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Multiplicity bound for any holomorphic function with LogQ and small slash orbit,
in a form suited for level-one quasimodular forms. -/
lemma orbit_order (hV : Space V) (hs : Stable V) [FiniteDimensional ℂ V]
    (g : ℍ → ℂ) (hg : g ∈ V) (hne : g ≠ 0)
    {N : ℕ} (hl : LogQ N g) :
    12*N ≤ 2*(finrank ℂ V)^2 := by
  let n := finrank ℂ V
  have hn : 0 < n := by
    have : Nontrivial V := ⟨⟨⟨g,hg⟩,0, fun e => hne (congrArg Subtype.val e)⟩⟩
    exact finrank_pos
  obtain ⟨f,⟨i,hi⟩,nw⟩ := hV.exists_prescribed ⟨g,hg⟩
    (fun e => hne (congrArg Subtype.val e)) hn le_rfl
  let W := (rows f).det
  have lw : LogQ N W := by
    let van (j : Fin n) := if j=i then N else 0
    have hlog (j) : LogQ (van j) (f j) := by
      unfold van
      split
      · subst j; rw [hi]; exact hl
      · exact hV (f j)
    have h := Vanish.det (v := none) (rows f) van (fun i j => jet_log (hlog j) i)
    rw [show ∑ j, van j = N by simp [van]] at h
    exact h
  have lw12 : LogQ (N*12) (W^12) := Vanish.pow (v := none) lw _
  have : Nonempty (Fin n) := ⟨i⟩
  have span := (hV.independent f nw).span_eq_top_of_card_eq_finrank (Fintype.card_fin n)
  let F := ofLogQ (W^12) (lw12.of_le (Nat.zero_le _))
    (twelfth (total n) W nw (slash_scalar hV hs f span))
  have hF : F ≠ 0 := by
    obtain ⟨z,hz⟩ := Function.ne_iff.mp nw
    exact fun e => (pow_ne_zero 12 hz) (DFunLike.congr_fun e z)
  have := order_le F hF lw12
  have h : total n ≤ (↑(2*n^2 : ℕ) : ℤ) := by push_cast; exact total_bound n
  change 12*N ≤ 2*n^2
  omega

end Wr
end OAI.NumberTheory.RankCircuits.XL.Quasi
