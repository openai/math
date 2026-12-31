module

public import OAI.NumberTheory.Langlands.Cube.Ribbon
public import OAI.NumberTheory.Langlands.Price.RCheap

/-!
# Rank estimate on resolved cubes
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands

open _root_.CategoryTheory Limits

namespace Price
open scoped ZeroObject

variable {C : TriCat.{0}} (P : Price C) (p : ℝ) {X Y Z : C}

/-- If `X → Y` factors through `F`, then the rank cost of `X` in bounding `Y`
can be replaced by the rank of `F`. -/
lemma r_factor {F : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : C.tri f g) (u : X ⟶ F) (v : F ⟶ Y) (e : u ≫ v = f) :
    P.r p Y ≤ P.r p F + P.r p Z := by
  exact (show P.RCheap p f (P.r p F) from ⟨_,u,v,e,le_rfl⟩).of_tri h

lemma r_trivial (h : IsZero X) : P.r p X = 0 := P.r_low (P.low_zero p h)

lemma r_factor_sum {ι : Type*} {F : ι → C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : C.tri f g) (u : ∀ i, X ⟶ F i) (v : ∀ i, F i ⟶ Y)
    (s : Finset ι) (e : ∑ i ∈ s, u i ≫ v i = f) :
    P.r p Y ≤ ∑ i ∈ s, P.r p (F i) + P.r p Z := by
  apply RCheap.of_tri h
  rw [← e]
  exact RCheap.sum s (fun i => ⟨_, u i, v i, rfl, le_rfl⟩)

lemma r_id_sum {ι : Type*} [Fintype ι] {F : ι → C}
    (u : ∀ i, X ⟶ F i) (v : ∀ i, F i ⟶ X) (e : ∑ i, u i ≫ v i = 𝟙 _) :
    P.r p X ≤ ∑ i, P.r p (F i) := by
  have h := P.r_factor_sum p (C.id₁ X) u v Finset.univ e
  rwa [P.r_trivial p (isZero_zero _), add_zero] at h

end Price

namespace Cube

variable {C : TriCat.{0}} (P : Price C) (p : ℝ) {n : ℕ}

/-- Cost for a resolved cube of dimension `n`. -/
def rCost (n : ℕ) : ℝ := (n + 1 : ℝ) * Fintype.card (Vtx n)

lemma rCost_one_le (n : ℕ) : 1 ≤ rCost n := by
  apply one_le_mul_of_one_le_of_one_le
  · simp
  · exact_mod_cast Fintype.card_pos

lemma layer_final (s : Layer n n) : s.val = fun _ => true := by
  have h : codim s.val = 0 := by simpa [s.property] using level_add_codim s.val
  ext i
  rw [codim] at h
  have := Finset.sum_eq_zero_iff_of_nonneg (by intros; exact Nat.zero_le _)
    |>.mp h i (Finset.mem_univ _)
  simpa using this

lemma layer_sum_bound (k : ℕ) (f : Layer n k → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ s, f s ≤ a) :
    ∑ s, f s ≤ Fintype.card (Vtx n) * a := by
  calc ∑ s, f s
      _ ≤ ∑ _s : Layer n k, a := Finset.sum_le_sum fun _ _ => h _
      _ = Fintype.card (Layer n k) * a := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_cast; exact Fintype.card_subtype_le _) ha

/-- One-step generation estimate (through-cost). The target cube Y needn't be resolved! -/
lemma Resolved.cheap {X Y : Vtx (n+1) ⥤ C} (h : Resolved X)
    (t : Vtx (n+1)) (ht : level t = n+1) (f : X ⟶ Y) (a : ℝ) (ha : 0 ≤ a)
    (low : ∀ s (k : ℕ), P.r (p - 1 - k) (X.obj s) ≤ a)
    (pen : ∀ s, level s = n → P.RCheap p (f.app s) a) :
    P.RCheap p (f.app t) (rCost (n+1) * a) := by
  obtain ⟨L,incl,out,d,diag,_,tot,entry,R,z⟩ := h
  let c : ℝ := Fintype.card (Vtx (n+1))
  have cost (k j : ℕ) :
      P.r (p - 1 - j) (R.Z k) ≤ k * (c * a) := by
    induction k generalizing j with
    | zero => simp [P.r_trivial _ R.zero]
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul]
      refine (P.r_triangle_right _ (R.tri k).ext).trans (add_le_add ?_ ?_)
      · simpa only [Nat.cast_add, Nat.cast_one, ← sub_sub] using ih (j+1)
      exact (P.r_id_sum _ (out k) (incl k) (tot k)).trans (layer_sum_bound _ _ ha
        (fun s => low s j))
  let u : Layer (n+1) (n+1) := ⟨t,ht⟩
  have : IsIso (out (n+1) u) := by
    refine ⟨incl _ u, ?_, diag _ u⟩
    rw [← tot, Fintype.sum_eq_single u]
    intro v hv
    exact (hv (Subtype.ext ((layer_final v).trans (layer_final u).symm))).elim
  have := (R.tri (n+1)).iso₁ (z _ (by omega))
  let e : R.Z (n+1) ≅ X.obj t := asIso (R.f (n+1) ≫ out _ u)
  let v := e.hom ≫ f.app t
  obtain ⟨E,j,hj⟩ := C.cone (R.g n)
  have eb : P.r p E = P.r (p - 1) (R.Z n) := by
    simpa using P.r_susp ((R.tri n).susp hj) (p - 1)
  have col (s : Layer (n+1) n) :
      f.app s ≫ delta Y s t = incl n s ≫ R.g n ≫ v := by
    rw [← naturality_delta]
    change delta X s u ≫ _ = _ ≫ _ ≫ (_ ≫ _) ≫ _
    rw [← entry n s u, ← R.comp]
    simp only [Category.assoc]
  have total' :
      ∑ s : Layer (n+1) n, (out n s ≫ f.app s) ≫ delta Y s t = R.g n ≫ v := by
    simp only [Category.assoc, col]
    simpa only [tot, Category.id_comp, Category.assoc] using
      (Preadditive.sum_comp Finset.univ (fun s => out n s ≫ incl n s) (R.g n ≫ v)).symm
  have first : P.RCheap p (R.g n ≫ v) (c * a) := by
    rw [← total']
    refine (Price.RCheap.sum Finset.univ
      (fun s => ((pen _ s.property).pre (out n s)).post (delta Y s t))).mono ?_
    exact layer_sum_bound _ _ ha (fun _ => le_rfl)
  have fin := (first.enlarge hj).pre e.inv
  unfold v at fin
  rw [Iso.inv_hom_id_assoc] at fin
  refine fin.mono ?_
  have cb : P.r p E ≤ n * (c * a) := by
    rw [eb]; simpa using cost n 0
  change _ ≤ (_ * c) * a
  have : 0 ≤ c * a := by unfold c; positivity
  push_cast
  linarith only [this, cb]

/-- One-step generation estimate. The target cube Y needn't be resolved! -/
lemma Resolved.r_le {X Y : Vtx (n+1) ⥤ C} (h : Resolved X)
    (t : Vtx (n+1)) (ht : level t = n+1) (f : X ⟶ Y) (a : ℝ) (ha : 0 ≤ a)
    (low : ∀ s q, q ≤ p - 1 → P.r q (X.obj s) ≤ a)
    (pen : ∀ s, level s = n → P.r p (Y.obj s) ≤ a)
    {Z : C} {g : Y.obj t ⟶ Z} (endpt : C.tri (f.app t) g) :
    P.r p (Y.obj t) ≤ P.r p Z + rCost (n+1) * a := by
  have low' (s) (k : ℕ) := low s (p - 1 - k) (sub_le_self _ (Nat.cast_nonneg k))
  rw [add_comm (P.r _ _)]
  exact (h.cheap P p t ht f a ha low'
    (fun s hs => Price.RCheap.tgt (pen s hs))).of_tri endpt

end Cube
end OAI.NumberTheory.Langlands
