module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionDet
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionWords
import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionHeight
import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionChains

/-!
# Rank bound at all large scales
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def SmallRank (B s : ℕ) (f : Series) (m : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (x n : I → ℕ) (W : J → Word),
    (∀ i, x i ≡ 1 [MOD s]) → (∀ i, x i ≤ m^513) → (∀ i, n i ≤ m^512) →
    (∀ j, (W j).deg ≤ 8*m^19) →
    (Matrix.of fun i j => ((W j).tag B f (x i)).coeff (n i)).rank < m^64

theorem small_rank {a : ℕ → ℂ} (hi : ∀ n, ∃ z : ℤ, (z : ℂ) = a n)
    (hg : a =o[atTop] (fun n : ℕ => (n : ℝ)))
    {p : Nat.Primes} {ι : PadicAlgCl p ≃+* ℂ}
    (h : Approx a p ι) :
    ∃ B s : ℕ, 0 < s ∧ ∀ᶠ m in atTop, SmallRank B s (qd^B * PowerSeries.mk a) m := by
  obtain ⟨B,k,N,hN,h⟩ := h
  refine ⟨B,p.val^k,pow_pos p.property.pos _,?_⟩

  let : NeZero N := ⟨hN⟩
  have hf : qd^B * PowerSeries.mk a ∈ integral := mul_mem (pow_mem qd_integral _)
    (mem_integral.mpr (by simpa using hi))
  have low := approximations hf (approximable_of_cols h)
  obtain ⟨K,high⟩ := arch_bound B (f := PowerSeries.mk a) (by simpa using hg)
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.pos
  filter_upwards [low, high, saving p K, eventually_gt_atTop 0]
    with m low high save hm
  intro I J _ _ x n W hx hxb hn hw
  obtain ⟨d,hsmall,low⟩ := low
  choose v mem err using fun j => low (W j) (hw j)
  let A := Matrix.of fun i j => (v j (x i)).coeff (n i)
  refine rank_lt_of_close (B := A) p ι (by positivity) (by positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp))
    (by positivity) save (fun i j => high _ (hw j) _ (hxb i) _ (hn i)) ?_ ?_ ?_
  · exact fun i j => mem_integral.mp (flag_integral (val_integral hf (W j)) _ _) _
  · intro i j
    have e := err j _ (hx i) (n i)
    rw [Pi.sub_apply, map_sub] at e
    exact e
  let L : Tagged →ₗ[ℂ] I → ℂ :=
    LinearMap.pi fun i => PowerSeries.coeff (n i) ∘ₗ LinearMap.proj (x i)
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Nat.mul_le_mul_left _ ((Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans
    (Submodule.finrank_map_le L (stamps N d)))).trans hsmall
  rintro _ ⟨j,rfl⟩
  exact ⟨v j, mem j, rfl⟩

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
