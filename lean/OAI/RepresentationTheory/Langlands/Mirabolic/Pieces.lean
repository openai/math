module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Row
public import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra
import OAI.NumberTheory.Langlands.SmRep.FG
import OAI.NumberTheory.Langlands.SmRep.Schur
import OAI.NumberTheory.Langlands.SmRep.CoinvExact

/-!
# The row spectrum detects vectors

For smooth column representations, twisted coinvariants detect vectors.
Here we work with the dual point of view (equivariant forms). Also the
spectrum of each vector is compactly supported.

We first prove detection for locally profinite separable commutative
ind-compact groups. Given a nonzero vector, its cyclic subrepresentation
has an irreducible quotient, necessarily given by a unitary character;
then use exactness of twisted coinvariants.
-/

noncomputable section

open Filter Set Topology

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

open SmRep

section

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G] (hc : IndCompact G)

include hc

lemma irred_char {π : SmRep G} (h : π.Irred) :
    ∃ χ : G →ₜ* Circle, ∀ g x, π.ρ g x = (χ g : ℂ) • x := by
  have := h.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : π)
  choose z hz using fun g => h.scalarEnd.central g (mul_comm g)
  have h₁ : z 1 = 1 :=
    smul_left_injective ℂ hx (by dsimp only; rw [← hz, ρ_one, one_smul])
  have hm (a b) : z (a*b) = z a * z b :=
    smul_left_injective ℂ hx (by simp [← hz, mul_smul])
  have c : Continuous z := by
    refine continuous_iff_continuousAt.mpr fun g => ?_
    have ht : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
      rw [← inv_mul_cancel g]; exact (continuous_const.mul continuous_id).tendsto _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (π.smooth x)] with k hk
    exact smul_left_injective ℂ hx (by
      dsimp only; rw [← hz, ← hz k, ← mul_inv_cancel_left g k, ρ_mul, hk])
  have norm (g) : ‖z g‖ = 1 := by
    obtain ⟨H,hg,hH⟩ := hc {g} (finite_singleton _)
    obtain ⟨a,ha,hmx⟩ := hH.exists_isMaxOn ⟨_,H.one_mem⟩ c.norm.continuousOn
    have pos : 0 < ‖z a‖ := lt_of_lt_of_le (by simp [h₁]) (hmx H.one_mem)
    have : g ∈ H := hg rfl
    apply mul_right_cancel₀ pos.ne'
    rw [one_mul]
    exact le_antisymm
      (by rw [← norm_mul, ← hm]; exact hmx (H.mul_mem this ha))
      (calc ‖z a‖
          = ‖z g‖ * ‖z (g⁻¹ * a)‖ := by rw [← norm_mul, ← hm, mul_inv_cancel_left]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmx (H.mul_mem (H.inv_mem this) ha)) (norm_nonneg _))
  exact ⟨{
    toFun := fun g => ⟨z g, by change dist _ 0 = 1; rw [dist_zero_right, norm]⟩
    map_one' := Subtype.ext h₁
    map_mul' := fun a b => Subtype.ext (hm a b)
    continuous_toFun := continuous_induced_rng.mpr c
  }, hz⟩

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

lemma detects {π : SmRep G} {x : π} (hx : x ≠ 0) :
    ∃ (χ : G →ₜ* Circle) (L : π →ₗ[ℂ] ℂ),
      L x ≠ 0 ∧ ∀ g v, L (π.ρ g v) = (χ g : ℂ) * L v := by
  obtain ⟨S,y,σ,p,-,rfl,hσ,-,hy⟩ := exists_irred_quot_span hx
  obtain ⟨χ,hχ⟩ := irred_char hc hσ
  let η : G →ₜ* ℂˣ :=
    ⟨Circle.toUnits.comp χ.toMonoidHom,
     Units.isEmbedding_val₀.continuous_iff.mpr (continuous_subtype_val.comp χ.continuous)⟩
  let i := ContinuousMonoidHom.id G
  have hn : Normalizes i η i := fun h u => ⟨_, mul_comm .., rfl⟩
  have q : π.coinvProj i η i (S.incl y) ≠ 0 := by
    intro he
    rw [← Hom.coinv_apply, ← map_zero ((Hom.coinv i η i S.incl).toLinearMap)] at he
    have hz := Hom.coinv_injective hn hc S.ses.injective he
    obtain ⟨r,hr⟩ := ((π.sub S).coinv_isCoinv hn).factor p.toLinearMap
      (fun u v => (p.comm u v).trans (hχ u _))
    exact hy ((hr y).symm.trans ((congrArg r hz).trans (map_zero r)))
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℂ q
  refine ⟨χ,L.comp (π.coinvProj i η i).toLinearMap, ne_zero_of_eq_one hL, fun g v => ?_⟩
  rw [LinearMap.comp_apply, show g = i g from rfl, (π.coinv_isCoinv hn).apply_ρ, map_smul]
  rfl

end

@[expose] public section

open Multiplicative

/-- The additive group of columns. -/
abbrev Col (m : ℕ) (K : Type) := Multiplicative (Fin m → K)

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {m : ℕ} {ψ : AddCharacter K}

/-- Value of the column character at a row parameter. -/
def wave (ψ : AddCharacter K) (x : Col m K) (r : Row m K) : ℂ :=
  ψ (r ⬝ᵥ x.toAdd)

variable (ψ)

lemma wave_lc (x : Col m K) : IsLocallyConstant (wave ψ x) :=
  (ψ.locallyConstant_ultra.comp (fun z => (z : ℂ))).comp_continuous
    (continuous_id.dotProduct continuous_const)

section
omit [LocalFld K] [IsUltrametricDist K]

lemma wave_one (r : Row m K) : wave ψ 1 r = 1 := by simp [wave]

lemma wave_mul (x y : Col m K) (r : Row m K) :
    wave ψ (x*y) r = wave ψ x r * wave ψ y r := by
  simp [wave, dotProduct_add]

lemma wave_inverse (x : Col m K) (r : Row m K) :
    wave ψ⁻¹ x⁻¹ r = wave ψ x r := by simp [wave]

variable {ψ}

lemma wave_sep (hψ : ψ ≠ 1) {r s : Row m K} (hrs : r ≠ s) :
    ∃ x, wave ψ x r ≠ wave ψ x s := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hrs
  by_contra! h
  apply hψ
  apply AddCharacter.ext
  intro t
  specialize h (ofAdd (Pi.single i (t / (r i - s i))))
  simp only [wave, toAdd_ofAdd, dotProduct_single] at h
  rw [AddCharacter.one_apply, ← mul_div_cancel₀ t (sub_ne_zero.mpr hi)]
  rw [sub_mul, ψ.map_sub, div_eq_one]
  exact Subtype.ext h

end

variable {ψ}

lemma wave_of_char (hψ : ψ ≠ 1) (χ : AddCharacter (Fin m → K)) :
    ∃ r : Row m K, ∀ x, χ x = ψ (r ⬝ᵥ x) := by
  let s (i : Fin m) : K →ₜ+ Fin m → K := {
    toFun := Pi.single (M := fun _ => K) i
    map_zero' := Pi.single_zero i
    map_add' := Pi.single_add (f := fun _ => K) i
    continuous_toFun := by exact continuous_single (A := fun _ => K) i
  }
  choose r hr using fun i => ψ.scale_surjective_ultra hψ (χ.comp (s i))
  refine ⟨r, fun x => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [χ.map_sum, dotProduct, ψ.map_sum]
  exact Finset.prod_congr rfl fun i _ => (DFunLike.congr_fun (hr i) (x i)).symm

variable (π : SmRep (Col m K))

/-- Eigenfunctional at row r. -/
def Sees (ψ : AddCharacter K) (r : Row m K) (L : π →ₗ[ℂ] ℂ) :=
  ∀ x v, L (π.ρ x v) = wave ψ x r * L v

lemma seen_ext (hψ : ψ ≠ 1) {v w : π}
    (h : ∀ r L, Sees π ψ r L → L v = L w) : v = w := by
  by_contra hn
  have hc : IndCompact (Col m K) := by
    intro S hf
    change Set (Fin m → K) at S
    obtain ⟨R,hR⟩ := (show S.Finite from hf).isCompact.isBounded.subset_closedBall 0
    have : IsUltrametricDist (Fin m → K) := ⟨fun x y z =>
      (dist_pi_le_iff (by positivity)).mpr fun i =>
        (IsUltrametricDist.dist_triangle_max _ (y i) _).trans
          (max_le_max (dist_le_pi_dist x y i) (dist_le_pi_dist y z i))⟩
    let H := IsUltrametricDist.closedBall_openAddSubgroup (Fin m → K)
      (show 0 < max R 1 by positivity)
    exact ⟨AddSubgroup.toSubgroup H.toAddSubgroup,
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1)),
      isCompact_closedBall (0 : Fin m → K) (max R 1)⟩
  obtain ⟨χ,L,ne,hL⟩ := detects hc (sub_ne_zero.mpr hn)
  obtain ⟨r,hr⟩ := wave_of_char hψ χ
  apply ne
  rw [map_sub, sub_eq_zero]
  refine h r L fun x v => ?_
  rw [hL, wave, ← hr]
  rfl

/-- Functional spectrum of a vector. -/
def spectrum (ψ : AddCharacter K) (v : π) : Set (Row m K) :=
  {r | ∃ L, Sees π ψ r L ∧ L v ≠ 0}

omit [IsUltrametricDist K] in
lemma compact_spectrum (hψ : ψ ≠ 1) (v : π) :
    ∃ C, IsCompact C ∧ spectrum π ψ v ⊆ C := by
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 1 :=
    by_contra fun h => hψ (AddCharacter.ext (not_exists_not.mp h))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp
    (show ∀ᶠ x : Fin m → K in 𝓝 0, π.ρ (ofAdd x) v = v from π.smooth v)
  refine ⟨_, isCompact_closedBall 0 (‖t‖/ε), ?_⟩
  rintro r ⟨L,hL,hv⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  by_contra! hi
  have pos : 0 < ‖r i‖ := lt_of_le_of_lt (by positivity) hi
  have hfix := h (y := Pi.single i (t / r i)) (by
    rw [dist_zero_right, Pi.norm_single, norm_div, div_lt_iff₀ pos, mul_comm]
    exact (div_lt_iff₀ hε).mp hi)
  have e := hL (ofAdd (Pi.single i (t / r i))) v
  rw [hfix, wave, toAdd_ofAdd, dotProduct_single, mul_div_cancel₀ _ (norm_pos_iff.mp pos)] at e
  exact ht (Subtype.ext (mul_right_cancel₀ hv (e.symm.trans (one_mul _).symm)))

end
end OAI.RepresentationTheory.Langlands.Mirabolic
