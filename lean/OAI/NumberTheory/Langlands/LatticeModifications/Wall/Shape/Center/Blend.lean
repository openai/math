module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Graph

/-!
# Blending auxiliary factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R} (c : S.Center)
open MvPolynomial

lemma tint_zero (n) : c.Tint 0 n := fun _ _ => Or.inl rfl

lemma Tint.add {c : S.Center} {q r : c.Ink} {n} (h : c.Tint q n) (k : c.Tint r n) :
    c.Tint (q+r) n := by
  intro e he
  simp only [Pi.add_apply]
  rcases h e he with h|⟨a,ha,ha'⟩
  · rw [h,zero_add]; exact k e he
  right
  rcases k e he with k|⟨b,hb,hb'⟩
  · rw [k,add_zero]; exact ⟨a,ha,ha'⟩
  obtain rfl : a = b := by omega
  exact ⟨a,ha.add hb,ha'⟩

lemma blended_zero : c.blended 0 = 0 := by simp [blended,tensor]

lemma blended_add (q r : c.Ink) :
    c.blended (q+r) = c.blended q + c.blended r := by
  simp [blended,tensor,add_mul,Finset.sum_add_distrib]

variable {A : Type*} [CommRing A] [Algebra ℚ A] (x : S.Panel → A)

private def Blendable (n) (y : A) :=
  ∃ q, c.Tint q n ∧ aeval x (c.blended q) = y

private lemma zero_blendable (n) : c.Blendable x n 0 := by
  exact ⟨0,c.tint_zero _, by rw [blended_zero,map_zero]⟩

private lemma blend_tensor (nil : ∀ i, x ⟨c.i,.inr i⟩ ^ (c.profile.dim i+1) = 0)
    (e : c.profile.Aux → ℕ) {p : MvPolynomial c.profile.Leg ℚ} {k}
    (h : p.IsHomogeneous k) :
    c.Blendable x (k + ∑ i, e i) (aeval x (c.tensor p e)) := by
  classical
  by_cases b : e ≤ c.profile.dim
  · refine ⟨fun a => if a=e then p else 0, ?_, ?_⟩
    · intro a _
      dsimp only
      split
      · subst a; exact Or.inr ⟨k,h,rfl⟩
      · exact Or.inl rfl
    rw [blended,Finset.sum_eq_single_of_mem e (Finset.mem_Iic.mpr b), ite_eq_left rfl]
    intro i _ ne
    rw [ite_eq_right ne,tensor,map_zero,zero_mul]
  have : ¬ ∀ i, e i ≤ c.profile.dim i := b
  obtain ⟨i,bi⟩ := not_forall.mp this
  have hz : ∏ j, x ⟨c.i,.inr j⟩ ^ e j = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ i) (pow_eq_zero_of_le
      (Nat.add_one_le_of_lt (not_le.mp bi)) (nil i))
  rw [tensor_eval,hz,mul_zero]
  exact c.zero_blendable ..

lemma tensor_monomial (d : S.Panel →₀ ℕ) (r : ℚ) :
    ∃ p e k, c.tensor p e = monomial d r ∧ p.IsHomogeneous k ∧
      k + ∑ i, e i = d.degree := by
  let y (i : c.profile.Leg) : MvPolynomial c.profile.Leg ℚ :=
    if (c.profile.word.get i).down then -X i else X i
  let f := fun i => d (c.idx (.inl i))
  let p := C r * ∏ i, y i ^ f i
  have h : p.IsHomogeneous (∑ i, f i) := by
    rw [← zero_add (∑ i, f i)]
    refine (isHomogeneous_C ..).mul (.prod _ _ _ ?_)
    intro i _
    have hy : (y i).IsHomogeneous 1 := by
      unfold y; split
      · exact (isHomogeneous_X ..).neg
      · exact isHomogeneous_X ..
    simpa using hy.pow (f i)
  have hl (i) : aeval (c.lining X) (y i) = (X (c.idx (.inl i)) : MvPolynomial _ ℚ) := by
    rw [idx_apply]
    unfold y; split
    · rename_i h; rw [map_neg,aeval_X,lining,ite_eq_left h,neg_neg]
    · rename_i h; rw [aeval_X,lining,ite_eq_right h]
  rw [Finsupp.degree_eq_sum, ← Equiv.sum_comp c.idx, Fintype.sum_sum_type]
  refine ⟨p,fun i => d (c.idx (.inr i)),_, ?_, h,rfl⟩
  rw [monomial_eq, Finsupp.prod_fintype]
  · rw [← Equiv.prod_comp c.idx, Fintype.prod_sum_type]
    simp only [tensor,p, map_mul,map_prod,map_pow,aeval_C,hl,← mul_assoc]
    rfl
  · simp

lemma exists_blend (nil : ∀ i, x ⟨c.i,.inr i⟩ ^ (c.profile.dim i+1) = 0)
    {n} {p : MvPolynomial S.Panel ℚ} (hp : p.IsHomogeneous n) :
    ∃ q, c.Tint q n ∧ aeval x (c.blended q) = aeval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact c.zero_blendable ..
  | add p q _ _ hp hq =>
    obtain ⟨u,hu,h₁⟩ := hp
    obtain ⟨v,hv,h₂⟩ := hq
    exact ⟨_,hu.add hv,by rw [blended_add,map_add,h₁,h₂,map_add]⟩
  | monomial d r hr =>
    have : Finsupp.degree d = n := by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hr
    obtain ⟨q,e,k,he,hk,hke⟩ := c.tensor_monomial d r
    rw [← he, ← this, ← hke]
    exact c.blend_tensor x nil e hk

lemma tensor_homogeneous {p : MvPolynomial c.profile.Leg ℚ} {k}
    (hp : p.IsHomogeneous k) (e) :
    (c.tensor p e).IsHomogeneous (k + ∑ i, e i) := by
  refine .mul ?_ (.prod _ _ _ ?_)
  · rw [← one_mul k]
    refine hp.aeval _ ?_
    intro i; rw [lining]; split
    · exact (isHomogeneous_X ..).neg
    · exact isHomogeneous_X ..
  · intro j _
    simpa using (isHomogeneous_X ℚ (⟨c.i,.inr j⟩ : S.Panel)).pow (e j)

lemma Tint.homogeneous {c : S.Center} {q : c.Ink} {n} (h : c.Tint q n) :
    (c.blended q).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  rcases h i (Finset.mem_Iic.mp hi) with h0 | ⟨k,hk,rfl⟩
  · rw [tensor,h0,map_zero,zero_mul]
    exact isHomogeneous_zero ..
  · exact c.tensor_homogeneous hk i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
