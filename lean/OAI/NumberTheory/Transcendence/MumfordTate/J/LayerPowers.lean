module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerSpaces
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualBase
public import OAI.NumberTheory.Transcendence.MumfordTate.J.JordanArch
import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerDensity
import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerAdLocal
import OAI.NumberTheory.Transcendence.MumfordTate.J.JordanPrime

/-! # Using the commutation criterion

To prove the needed dimensions it suffices to show the relevant slope
or layer space equals a tangent space. Here, using adjoint stability
and commutation of powers, we handle this equality, modulo

* the tangent space upper bound itself (linearization);
* exclusion of a detection functional against some weight (Tate).

In the mod p case, we use a Jordan exponent to deduce commutation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Layer

open Matrix Depth Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n]
variable {p : Nat.Primes} {G : Model n} {K : IntermediateField ℚ ℂ}
  {ρ : GK K →* GL n ZHat}
  {r a m d B : ℕ} {wt : Fin r → Fin m → ℤ}

def exponent (n : Type) [Fintype n] : ℕ :=
  Jordan.bound (Fintype.card n ^ 2)

lemma exponent_pos (n : Type) [Fintype n] : 0 < exponent n := Jordan.bound_pos _

section
/-! ## Char zero -/
local notation "k" => Qpbar p
local notation "H" => MonoidHom.range (localRep ρ p)
local notation "S" => G.pts k
local notation "W" => slopeSpace p H

lemma Cert.slope_eq
    {ν : Fin r → Cochar n k} {eqns : Fin a → Eqn n k} {χ : Fin m → Eqn n k}
    (h : Cert G ν B d wt eqns χ) (hg : G.Good) (rep : IsRep G ρ)
    (le : W ≤ tangent eqns) (hs : ¬ Detected wt χ W) :
    W = tangent eqns := by
  have st : Stable S W := by
    apply (DenseAt.of_depth hg rep p 2 2).stable
    rintro _ ⟨x,⟨hx,-⟩,rfl⟩
    exact slopeSpace_adj p x fun y hy ↦ (H).mul_mem ((H).mul_mem hx hy) ((H).inv_mem hx)
  by_contra ne
  refine hs ((h.detection W le st).2 ?_ ne)
  have br := (h.detection W le st).1
  let J := (H ⊓ depth p n 2).map (GeneralLinearGroup.map (Zp_Qpbar p))
  apply (DenseAt.of_depth hg rep p 2 _).powers
  intro x hx y hy U hU
  suffices ∀ z ∈ J, adj z U - U ∈ W from by
    have f := (W).sub_mem (this _ (J.mul_mem (J.pow_mem hx B) (J.pow_mem hy B)))
      (this _ (J.mul_mem (J.pow_mem hy B) (J.pow_mem hx B)))
    simpa only [sub_sub_sub_cancel_right] using f
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  refine AdLocal.adj_trivial p (algebraMap ℚ_[p] k)
    (algebraMap_isometry _ _) H (tangent eqns) ?_ W ?_ hz hz' U hU
  · rintro _ ⟨g,rfl⟩
    exact h.stable _ (G.map_mem (Zp_Qpbar p) (rep.localRep_mem p g))
  · exact fun X hX ↦ br _ (mem_extend _ hX)

end

section
/-! ## Mod p -/
local notation "k" => kbar p
local notation "H" => MonoidHom.range (redRep ρ p)
local notation "A" => inertiaImage ρ p
local notation "W" => layerSpace p A

lemma finite_redRep (ρ : GK K →* GL n ZHat) (p : Nat.Primes) :
    Finite (redRep ρ p).range := by
  change ((redRep ρ p).range : Set (GL n (kbar p))).Finite
  refine Set.Finite.subset (Set.finite_range (GeneralLinearGroup.map (castF p))) ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨GeneralLinearGroup.map PadicInt.toZMod (localRep ρ p g), rfl⟩

lemma Cert.layer_eq
    {ν : Fin r → Cochar n k} {eqns : Fin a → Eqn n k} {χ : Fin m → Eqn n k}
    (h : Cert G ν (exponent n) d wt eqns χ)
    (hp : 2*Fintype.card n^2 ≤ p.val) (rep : IsRep G ρ)
    {c : Cover G} (res : ResidualPlus c ρ p) (rb : RB G ρ p (2 * exponent n))
    (le : W ≤ tangent eqns) (hs : ¬ Detected wt χ W) :
    W = tangent eqns := by
  have dense := DenseAt.of_RB rb
  have st : Stable H W := by
    rintro _ ⟨g,rfl⟩
    exact layerSpace_adj p (localRep ρ p g) (fun _ hy ↦ conj_mem_inertiaImage ρ p g hy)
  have st' := (dense.mono (by have := exponent_pos n; omega)).stable st
  by_contra ne
  obtain ⟨br,crit⟩ := h.detection W le st'
  refine hs (crit (dense.powers ?_) ne)
  let L := tangent eqns
  have sl : Stable H L := h.stable.mono (by rintro _ ⟨g,rfl⟩; exact rep.redRep_mem p g)
  have := finite_redRep ρ p
  refine (powersCommute_iff sl st _).mpr (Jordan.pow_commute p _ ?_ _ ?_)
  · refine le_trans (Submodule.finrank_quotient_le _) (L.finrank_le.trans ?_)
    simp [Module.finrank_matrix, sq]
  · rintro ⟨z,hz⟩ ⟨i,hi⟩
    replace hi : z ^ p.val ^ i = 1 := congrArg Subtype.val hi
    rw [qAdj_one]
    obtain ⟨x,hx,rfl⟩ := res.primary z i hz hi
    intro U hU
    obtain ⟨Y,hY,Z,hZ,e⟩ := adj_residue p (castF p) hp x ⟨i,hi⟩ A hx L (sl _ hz) U hU
    exact e.symm ▸ br _ (mem_extend _ hY) Z hZ
end

end OAI.NumberTheory.Transcendence.MumfordTate.J.Layer
