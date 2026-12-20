module
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {G : Scale} {f : ℕˢ → G.R} {n : ℕˢ}

private theorem test (hn : (n:ℝˢ) ≼ₐ[horizonH] 1) :
    Testable (HFin (n+1)) := by
  rw [testable_iff_card, hcard_hFin, show ((n+1:ℕˢ):ℝˢ) = n+1 by standardize; norm_cast]
  trop

theorem Legal.maxNat (hf : Legal f) (hn : (n:ℝˢ) ≼ₐ[horizonH] 1) :
    ∃ i ≤ n, ∀ j ≤ n, f j ≤ f i := by
  have := test hn
  have : Nonempty (HFin (n+1)) := by standardize; infer_instance
  obtain ⟨i,hi⟩ := Legal.exists_max (f := fun i : HFin (n+1) => f (hval i)) (by legal)
  refine ⟨hval i,by standardize; omega,fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k : HFin (n+1), j = hval k := by
    standardize with hj; exact ⟨⟨j,by omega⟩,rfl⟩
  exact hi k

theorem Legal.liftNat (hf : Legal f) (hn : (n:ℝˢ) ≼ₐ[horizonH] 1) :
    ∃ g : ℕˢ ⟶ᵢ ℝˢ, (∀ i, G.Mod (g i)) ∧ (∀ i, G.res (g i) = f (min i n)) := by
  have := test hn

  obtain ⟨g,hg,e⟩ := Legal.liftRes (f := fun i : HFin (n+1) => f (hval i)) (by legal)
  obtain ⟨v,hv⟩ : ∃ v : ℕˢ ⟶ᵢ ℝˢ,
      ∀ i, ∃ j : HFin (n+1), hval j = min i n ∧ v i = g j := by
    standardize
    exact ⟨fun i => g ⟨min i n,by omega⟩, fun i => ⟨_,rfl,rfl⟩⟩
  refine ⟨v, fun i => ?_,fun i => ?_⟩ <;> obtain ⟨j,ej,t⟩ := hv i
  · rw [t]; exact hg _
  rw [t,← ej]; exact congrFun e.symm j

theorem Legal.approxNat (hf : Legal f) (hn : (n:ℝˢ) ≼ₐ[horizonH] 1) :
    ∃ g : ℕˢ ⟶ᵢ ℝˢ, ∀ i ≤ n, g i =ₐ[G.v] (f i).val := by
  obtain ⟨g,h,e⟩ := hf.liftNat hn
  exact ⟨g,fun i hi => by simpa only [e,min_eq_left hi] using Scale.res_approx (h i)⟩

end OAI.NumberTheory.RankCircuits.NSA
