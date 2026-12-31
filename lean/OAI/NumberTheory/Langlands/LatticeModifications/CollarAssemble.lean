module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.Speeds

/-! # Assembling a fan -/
public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Arrangement.boxSpeed_rat {n : ℕ} {E Leg : Type} (A : Arrangement n E Leg)
    (p : ℕ) {w : A.clock.Panel → ℝ} (h : ∀ i, ∃ r : ℚ, (r : ℝ) = w i) (v) :
    ∃ r : ℚ, (r : ℝ) = A.boxSpeed p w v := by
  rw [Arrangement.boxSpeed]
  cases v with
  | inr i => exact h _
  | inl i =>
    cases i using Fin.cases with
    | succ _ => exact h _
    | zero =>
      rcases A.profile.boxWeight_frame p (w ∘ A.panelEquiv) with H | ⟨j,_,hj⟩
      · rw [H.2]
        exact ⟨1, Rat.cast_one⟩
      · obtain ⟨r,hr⟩ := h (A.panelEquiv (.inl j))
        exact ⟨p*r, by rw [hj,Rat.cast_mul,Rat.cast_natCast,hr]; rfl⟩

namespace Wall

private lemma clear {I : Type} [Finite I] (x : I → ℝ) (p : ∀ i, 0 < x i)
    (r : ∀ i, ∃ q : ℚ, (q : ℝ) = x i) :
    ∃ W : ℕ+, ∀ i, ∃ b : ℕ+, (b : ℝ) = x i * W := by
  choose q h using r
  let _ := Fintype.ofFinite I
  let W : ℕ+ := ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos⟩
  use W
  intro i
  obtain ⟨k, hk⟩ := show (q i).den ∣ (W : ℕ) from
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  let z := (q i).num * (k : ℤ)
  have hz : (z : ℝ) = x i * W := by
    rw [show (W : ℝ) = (W : ℕ) from rfl,hk,Nat.cast_mul,← h, ← mul_assoc]
    unfold z
    rw [Int.cast_mul,Int.cast_natCast]
    congr 1
    rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast (q i).den_pos.ne')]
  have zp : 0 < (z : ℝ) := hz.symm ▸ mul_pos (p i) (by positivity)
  have zp' : 0 < z := by exact_mod_cast zp
  refine ⟨⟨z.toNat,by omega⟩,?_⟩
  rw [← hz]
  change (z.toNat : ℝ) = _
  exact_mod_cast Int.toNat_of_nonneg zp'.le

lemma exists_fan {R : Roster} {S : Shape R} (w : S.Depths)
    (p : ∀ i, Profile.Fast R.p (w i))
    (r : ∀ i v, ∃ q : ℚ, (q : ℝ) = w i v) :
    ∃ f : Fan S, ∀ i v, (f.vec i v : ℝ) = w i v * f.W := by
  obtain ⟨W,b⟩ := clear (Sigma.uncurry w) (fun _ => (p _).pos _) (fun _ => r ..)
  choose v hv using b
  refine ⟨⟨W,fun i j => v ⟨i,j⟩,fun i => ?_⟩,fun _ _ => hv _⟩
  simp_rw [hv]
  exact (p i).scale (by positivity)

end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
