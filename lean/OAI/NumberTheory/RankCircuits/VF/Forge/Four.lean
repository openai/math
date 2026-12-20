module
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open Square Classical


namespace Four
variable {K S : Type} [Field K] [NumberField K] [Fintype S] [DecidableEq S]

def Dot (A : Matrix S S K) := Integral A ∧ rowHt A ≤ 0

omit [DecidableEq S] in
theorem Dot.neg {A : Matrix S S K} (a : Dot A) : Dot (-A) :=
  ⟨a.1.neg,by rw [rowHt_neg]; exact a.2⟩

theorem dot_one : Dot (1 : Matrix S S K) := ⟨integral_one,rowHt_one.le⟩

theorem gate (P D E X : Matrix S S K)
    (p : Integral P) (d : Dot D) (e : Dot E) (x : Dot X)
    (unit : X * X = 1) (off : E * X * D = 0) :
    let M := D * P * E + X
    Integral M ∧ rowHt M ≤ rowHt P + 1 ∧ ∃ B, Integral B ∧ B * M = 1 := by
  have v : Integral (D * P * E) := (d.1.mul p).mul e.1
  refine ⟨v.add x.1,(rowHt_add ..).trans (add_le_add_left (max_le ?_ ?_) _),
    X + -(X * (D * P * E) * X), x.1.add (((x.1.mul v).mul x.1).neg),?_⟩
  · linarith [rowHt_mul D P,rowHt_mul (D*P) E,d.2,e.2]
  · exact x.2.trans (rowHt_nonneg _)
  · have t : (D * P * E) * X * (D * P * E) = 0 := by
      calc
        _ = (D * P) * (E * X * D) * (P * E) := by simp [mul_assoc]
        _ = _ := by simp [off]
    generalize D * P * E = R at *
    rw [add_mul,mul_add,neg_mul,mul_add,mul_assoc (X*R) X X,unit,mul_one,
      mul_assoc X R X,mul_assoc X (R*X),t]
    simp [add_comm]

omit [DecidableEq S] in
private theorem bits (he : Even (Nat.card S)) :
    ∃ (b : S → Bool) (f : S → S), (∀ i, f (f i) = i) ∧ ∀ i, b (f i) = !b i := by
  obtain ⟨m,e⟩ := he
  let g : S ≃ (Bool × Fin m) := Fintype.equivOfCardEq (by
    rw [Nat.card_eq_fintype_card] at e
    simp [e,two_mul])
  exact ⟨fun i => (g i).1,fun i => g.symm (!(g i).1,(g i).2),by simp,by simp⟩

theorem halves (he : Even (Nat.card S)) :
    ∃ D E X : Matrix S S K, Dot D ∧ Dot E ∧ Dot X ∧ D + E = 1 ∧ X * X = 1 ∧
      D * E = 0 ∧ E * D = 0 ∧ D * X * D = 0 ∧ E * X * E = 0 := by
  obtain ⟨b,f,ff,bf⟩ := bits he
  let D (j : Bool) : Matrix S S K := Matrix.diagonal (fun i => if b i = j then 1 else 0)
  let X : Matrix S S K := Matrix.of fun i j => if f i = j then 1 else 0
  have dot j : Dot (D j) := by
    constructor
    · intro i k; simp only [D,Matrix.diagonal_apply]; split_ifs <;> simp [isIntegral_zero,isIntegral_one]
    · simp [D,rowHt_le,Matrix.diagonal_apply, apply_ite]
      intro i; split <;> simp
  have swap j : D j * X * D j = 0 := by
    ext i k
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, X,
      Matrix.of_apply, Matrix.zero_apply]
    by_cases h : f i = k
    · subst k; rw [bf]; cases b i <;> cases j <;> simp
    · simp [h]
  refine ⟨D true,D false,X,dot _,dot _,?_,?_,?_,?_,?_,swap _,swap _⟩
  · constructor
    · intro i j; simp only [X,Matrix.of_apply]; split <;> simp [isIntegral_zero,isIntegral_one]
    · simp [X,rowHt_le,apply_ite]
  · ext i k; cases h : b i <;> simp [D,h,Matrix.diagonal_apply,Matrix.one_apply]
  · ext i k; rw [Matrix.mul_apply,Finset.sum_eq_single (f i)]
    · simp [X,ff,Matrix.one_apply]
    · intro j _ h; simp [X,Ne.symm h]
    · simp
  all_goals
    ext i k; cases h : b i <;> simp [D,Matrix.diagonal_apply,h]
    rintro g rfl; simp_all

theorem four (he : Even (Nat.card S)) (P : Matrix S S K) (p : Integral P) :
    let good := fun M : Matrix S S K =>
      Integral M ∧ rowHt M ≤ rowHt P + 1 ∧ ∃ B, Integral B ∧ B * M = 1
    ∃ a b c d, good a ∧ good b ∧ good c ∧ good d ∧ P = (a + b) + (c + d) := by
  obtain ⟨D,E,X,d,e,x,one,xx,de,ed,ds,es⟩ := halves (K:=K) he
  refine ⟨_,_,_,_,
    gate P D D X p d d x xx ds,
    gate P E E (-X) p e e x.neg (by simp [xx]) (by simp [es]),
    gate P D E 1 p d e dot_one (by simp) (by simp [ed]),
    gate P E D (-1) p e d dot_one.neg (by simp) (by simp [de]),?_⟩
  conv_lhs => rw [← one_mul P, ← mul_one ((1 : Matrix S S K)*P), ← one]
  rw [add_mul,add_mul,mul_add,mul_add]
  abel

end Four

end OAI.NumberTheory.RankCircuits.VF.Forge
