module
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.NumberTheory.RankCircuits.XL.Reef.Island
public import OAI.NumberTheory.RankCircuits.XL.Reef.Hinge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S]

def slide (x y : R) : VariableChange R := ⟨1,x,0,y⟩

abbrev move (E : WeierstrassCurve R) (x y : R) := slide x y • E

section
variable (E : WeierstrassCurve R) (x y : R)

lemma map_move (f : R →+* S) :
    (move E x y).map f = move (E.map f) (f x) (f y) := by
  unfold move
  rw [← map_variableChange]
  congr 1
  ext <;> simp [VariableChange.map,slide]

lemma move_move (u v) :
    move (move E x y) u v = move E (x+u) (y+v) := by
  unfold move
  rw [← mul_smul]
  congr 1
  ext <;> simp [VariableChange.mul_def,slide,add_comm]

lemma move_a₁ : (move E x y).a₁ = E.a₁ := by
  simp [move,variableChange_a₁,slide]

lemma move_a₂ : (move E x y).a₂ = E.a₂ + 3*x := by
  simp [move,variableChange_a₂,slide]

lemma move_a₃ : (move E x y).a₃ = E.a₃ + x*E.a₁ + 2*y := by
  simp [move,variableChange_a₃,slide]

lemma move_a₄ : (move E x y).a₄ = E.a₄ + 2*x*E.a₂ - y*E.a₁ + 3*x^2 := by
  simp [move,variableChange_a₄,slide]

lemma move_a₆ : (move E x y).a₆ = E.a₆ + x*E.a₄ + x^2*E.a₂ + x^3 - y*E.a₃ - y^2 - x*y*E.a₁ := by
  simp [move,variableChange_a₆,slide]

lemma move_Δ : (move E x y).Δ = E.Δ := by
  simp [move,variableChange_Δ,slide]

lemma move_c₄ : (move E x y).c₄ = E.c₄ := by
  simp [move,variableChange_c₄,slide]

lemma move_b₂ : (move E x y).b₂ = E.b₂ + 12*x := by
  simp [move,variableChange_b₂,slide]

lemma move_b₄ : (move E x y).b₄ = E.b₄ + x*E.b₂ + 6*x^2 := by
  simp [move,variableChange_b₄,slide]

lemma move_b₆ : (move E x y).b₆ = E.b₆ + 2*x*E.b₄ + x^2*E.b₂ + 4*x^3 := by
  simp [move,variableChange_b₆,slide]

end

namespace Hinge
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

variable {x y : F}

lemma b4 (h : Hinge E) : E.b₄ = 0 := by simp [b₄,h.a₃,h.a₄]
lemma b6 (h : Hinge E) : E.b₆ = 0 := by simp [b₆,h.a₃,h.a₆]
lemma c4 (h : Hinge E) : E.c₄ = (E.a₁^2 + 4*E.a₂)^2 := by simp [c₄,h.b4,b₂]

lemma map_iff {K : Type*} [Field K] (f : F →+* K) :
    Hinge (E.map f) ↔ Hinge E := by
  exact ⟨fun h => ⟨by simpa using h.a₃,by simpa using h.a₄,by simpa using h.a₆⟩,
    fun h => ⟨by simp [h.a₃],by simp [h.a₄],by simp [h.a₆]⟩⟩

lemma eqn (h : Hinge (move E x y)) : E.toAffine.Equation x y := by
  rw [Affine.equation_iff]; unfold toAffine
  have h6 := h.a₆
  rw [move_a₆] at h6
  linear_combination -h6

lemma not_ns (h : Hinge (move E x y)) : ¬E.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff']; unfold toAffine
  have h3 := h.a₃
  have h4 := h.a₄
  rw [move_a₃] at h3
  rw [move_a₄] at h4
  rintro ⟨-,h'|h'⟩
  · apply h'; linear_combination -h4
  · apply h'; linear_combination h3

private lemma unique_zero (h : Hinge E) (hx : Hinge (move E x y)) :
    x = 0 ∧ y = 0 := by
  have hz : x = 0 := of_not_not (fun ne => hx.not_ns (h.smooth hx.eqn ne))
  exact ⟨hz,h.y_zero hx.eqn hz⟩

lemma unique {u v} (h : Hinge (move E x y)) (hu : Hinge (move E u v)) :
    x = u ∧ y = v := by
  rw [← sub_eq_zero,← sub_eq_zero (a:=y)]
  apply unique_zero hu
  rwa [move_move,add_sub_cancel,add_sub_cancel]

lemma numerator (h : Hinge (move E x y)) : 18*E.b₆ - E.b₂*E.b₄ = x*E.c₄ := by
  have h4 := h.b4
  have h6 := h.b6
  rw [move_b₄] at h4
  rw [move_b₆] at h6
  rw [c₄]
  linear_combination 18*h6 - (E.b₂ + 12*x)*h4

variable [IsAlgClosed F]

private lemma repeated (P : Cubic F) (ha : P.a ≠ 0) (hd : P.discr = 0) :
    ∃ x y, (Cubic.map (RingHom.id F) P).roots = {x,x,y} := by
  obtain ⟨x,y,z,e⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id F) ha).mp
    (IsAlgClosed.splits _)
  by_cases h : x = y
  · subst y; exact ⟨x,z,e⟩
  by_cases h' : x = z
  · subst z
    exact ⟨x,y,e.trans (congrArg (Multiset.cons x) (Multiset.cons_swap y x 0))⟩
  by_cases h'' : y = z
  · subst z
    exact ⟨y,x,e.trans ((Multiset.cons_swap x y {y}).trans
      (congrArg (Multiset.cons y) (Multiset.cons_swap x y 0)))⟩
  exact ((Cubic.discr_ne_zero_iff_roots_ne ha e).mpr ⟨h,h',h''⟩ hd).elim

private lemma locate_odd (hd : E.Δ = 0) (h2 : (2:F) ≠ 0) :
    ∃ x y, Hinge (move E x y) := by
  have ha : (4:F) ≠ 0 := by rw [show (4:F) = 2*2 by ring]; exact mul_ne_zero h2 h2
  have ha' : E.twoTorsionPolynomial.a ≠ 0 := ha
  obtain ⟨x,u,e⟩ := repeated _ ha' (by rw [twoTorsionPolynomial_discr,hd,mul_zero])
  have hb : E.b₂ = 4 * -(x+x+u) := Cubic.b_eq_three_roots ha' e
  have hc : 2 * E.b₄ = 4 * (x*x + x*u + x*u) := Cubic.c_eq_three_roots ha' e
  have hd' : E.b₆ = 4 * -(x*x*u) := Cubic.d_eq_three_roots ha' e
  let y := -(E.a₃ + x*E.a₁)/2
  have h3 : (move E x y).a₃ = 0 := by
    rw [move_a₃]; unfold y
    field_simp; ring
  refine ⟨x,y,h3,?_,?_⟩
  · have h4 : (move E x y).b₄ = 0 := by
      rw [move_b₄,hb]
      apply mul_left_cancel₀ h2
      linear_combination hc
    simpa [b₄,h3,h2] using h4
  · have h6 : (move E x y).b₆ = 0 := by
      rw [move_b₆,hb,hd']
      linear_combination x*hc
    simpa [b₆,h3,ha] using h6

private lemma locate_two [CharP F 2] (hd : E.Δ = 0) : ∃ x y, Hinge (move E x y) := by
  have h2 : (2:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have h3 : (3:F) = 1 := by linear_combination h2
  by_cases h : E.a₁ = 0
  · have ha : E.a₃ = 0 := by simpa [Δ_of_char_two,h] using hd
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-E.a₄) (by decide : 0 < 2)
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
      (E.a₆ + x*E.a₄ + x^2*E.a₂ + x^3) (by decide : 0 < 2)
    exact ⟨x,y,by simp [move_a₃,h,ha,h2],by simp [move_a₄,h,h2,h3,hx],
      by rw [move_a₆,hy,ha,h]; ring⟩
  let x := -E.a₃ / E.a₁
  let y := (E.a₄ + x^2) / E.a₁
  have e₃ : (move E x y).a₃ = 0 := by
    rw [move_a₃,h2]
    unfold x; rw [div_mul_cancel₀ _ h]; ring
  have e₄ : (move E x y).a₄ = 0 := by
    rw [move_a₄,h2,h3]
    unfold y; rw [div_mul_cancel₀ _ h]; ring
  refine ⟨x,y,e₃,e₄,?_⟩
  have hzero : (move E x y).Δ = 0 := (move_Δ ..).trans hd
  simpa [Δ_of_char_two,b₈_of_char_two,e₃,e₄,move_a₁,h] using hzero

lemma locate {q : Nat.Primes} (D : WeierstrassCurve (ZMod q.val)) (hd : D.Δ = 0) :
    ∃ x y, Hinge (move D x y) := by
  let K := AlgebraicClosure (ZMod q.val)
  have h : (island D K).Δ = 0 := by rw [island,map_Δ,hd,map_zero]
  obtain ⟨x,y,he⟩ : ∃ x y, Hinge (move (island D K) x y) := by
    by_cases hq : q.val = 2
    · have : CharP K 2 := hq ▸ (inferInstance : CharP K q.val)
      exact locate_two h
    apply locate_odd h
    have hne : ¬ q.val ∣ 2 := by
      rwa [Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two]
    exact_mod_cast (CharP.cast_eq_zero_iff K q.val 2).not.mpr hne
  have he' := (map_iff (frobenius K q.val)).mpr he
  rw [map_move,Island.frob_ok] at he'
  obtain ⟨hx,hy⟩ := he'.unique he
  obtain ⟨x,rfl⟩ := (pow_fixed_iff K x).mp hx
  obtain ⟨y,rfl⟩ := (pow_fixed_iff K y).mp hy
  exact ⟨x,y,(map_iff (surf q K)).mp (by rw [map_move]; exact he)⟩

end Hinge
end OAI.NumberTheory.RankCircuits.XL.Reef
