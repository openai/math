module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Screen

import OAI.LinearAlgebra.Langlands.PointedCone.ConeOpen
import Mathlib.Tactic.Module

/-! Rational splitting of positive prices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open LinearAlgebra.Langlands

open AG Space _root_.CategoryTheory

section
open Filter Topology TensorProduct RealCoeff

variable {M : Type*} [AddCommGroup M] {C : PointedCone ℝ (RealCoeff M)}

lemma positive_induction {P : RealCoeff M → Prop} (x : RealCoeff M) (hx : x ∈ C.algInterior)
    (base : ∀ m, of m ∈ C.algInterior → P (of m))
    (add : ∀ ⦃x y⦄, P x → P y → P (x+y))
    (scale : ∀ ⦃r : ℝ⦄ ⦃x⦄, 0 < r → P x → P (r • x)) : P x := by
  let Good (y : RealCoeff M) :=
    ∀ z, Rational (z-y) → z ∈ C.algInterior → P z
  have start : Good 0 := by
    intro z h hz
    rw [sub_zero] at h
    obtain ⟨n,pos,m,e⟩ := h
    rw [← Nat.cast_smul_eq_nsmul ℝ] at e
    have np : 0 < (n:ℝ) := by positivity
    have p := base m (e ▸ C.algInterior.smul_mem np hz)
    rw [← e] at p
    rw [← inv_smul_smul₀ np.ne' z]
    exact scale (inv_pos.mpr np) p
  suffices ∀ b y, Good y → Good (y+b) by
    exact this x 0 start x (by rw [zero_add,sub_self]; exact rational_zero) hx
  intro b
  induction b using TensorProduct.inductionOn with
  | add a b u v => exact fun y h => add_assoc y a b ▸ v _ (u _ h)
  | tmul r m =>
    have : r ⊗ₜ[ℤ] m = r • of m := by
      change _ = r • ((1:ℝ) ⊗ₜ[ℤ] m)
      rw [smul_tmul', smul_eq_mul,mul_one]
    rw [this]
    intro y ih z h hz
    obtain ⟨⟨a,b⟩,⟨ha,hb⟩,g⟩ := (nhds_basis_Ioo (a := (0:ℝ))).mem_iff.mp
      (PointedCone.eventually_algInterior hz (of m))
    have k (c : ℚ) (hc : (c:ℝ) - r ∈ Set.Ioo a b) : P (z + ((c:ℝ)-r) • of m) := by
      refine ih _ ?_ (g hc)
      rw [show _ - y = (z - (y + r • of m)) + (c:ℝ) • of m by module,
        Rat.cast_smul_eq_qsmul]
      exact h.add ((rational_of m).smul c)
    obtain ⟨c,ca,cr⟩ := exists_rat_btwn (show r+a < r by linarith)
    obtain ⟨d,dr,db⟩ := exists_rat_btwn (show r < r+b by linarith)
    have t := add (scale (sub_pos.mpr dr) (k c ⟨by linarith,by linarith⟩))
      (scale (sub_pos.mpr cr) (k d ⟨by linarith,by linarith⟩))
    rw [show _ + _ = ((d:ℝ)-c) • z by module] at t
    have p := sub_pos.mpr (cr.trans dr)
    rw [← inv_smul_smul₀ p.ne' z]
    exact scale (inv_pos.mpr p) t

end

lemma spectrum : BreaksLight := by
  intro k _ X G x hx
  refine positive_induction (P := fun z =>
    ∃ (n : ℕ) (L : Fin (n+1) → ELine G) (c : Fin (n+1) → ℝ),
      (∀ i, EPicR.cls (L i) ∈ G.positive) ∧ (∀ i, 0 < c i) ∧
        z = ∑ i, c i • EPicR.cls (L i)) x hx ?_ ?_ ?_
  · intro m p
    induction m with | cls L =>
    exact ⟨0,fun _ => L,fun _ => 1,fun _ => p,fun _ => zero_lt_one, by simp [EPicR.cls]⟩
  · rintro _ _ ⟨m,L,c,p,q,rfl⟩ ⟨n,L',c',p',q',rfl⟩
    refine ⟨m+1+n,?_⟩
    rw [Nat.add_assoc (m+1)]
    refine ⟨Fin.append L L',Fin.append c c',?_,?_,?_⟩
    · exact Fin.addCases (motive := fun i => EPicR.cls (Fin.append L L' i) ∈ G.positive)
        (by simpa) (by simpa)
    · exact Fin.addCases (motive := fun i => 0 < Fin.append c c' i)
        (by simpa) (by simpa)
    · symm
      rw [Fin.sum_univ_add]
      simp
  · rintro r _ hr ⟨n,L,c,p,q,rfl⟩
    exact ⟨n,L,fun i => r*c i,p,fun _ => mul_pos hr (q _), by
      simp [Finset.smul_sum,mul_smul]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
