module

public import OAI.NumberTheory.Langlands.Tensor.Hidden

/-!
# Restrictions and sums after hiding sites
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Test

open Finset

variable {X Y K α β γ : Type} [Field K] [Fintype Y]
  [Finite α] [Finite β] [Finite γ]

private theorem hide_step_right (y : Y) (C : Format (X ⊕ Y) γ)
    (t : α × γ → K) (M : Matrix β α K) :
    hide (mk ((Format.single (.inr y)).prod C) (act M t)) ⊆
    hide (mk ((Format.single (.inr y)).prod C) t) := by
  classical
  obtain ⟨δ,_,B,f,h⟩ := C.exists_sees
  have hs (a : Type) :
      ((Format.single (.inr y)).prod C).Sees B (fun i : a × γ => f i.2) := by
    intro x _ _
    simpa using h x _ _
  intro u hu
  obtain ⟨w,l,rfl⟩ := (mem_hide_mk (hs β)).mp hu
  rw [mem_hide_mk (hs α)]
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  have ex : ∃ v : Y → γ → K, ∀ z, z ≠ y →
      (∀ i j, C.eqAt (.inr z) i j → v z i = v z j) ∧
      ∀ b i, w z (b,i) = v z i := by
    cases isEmpty_or_nonempty β
    · exact ⟨0,by simp⟩
    rename_i hβ
    obtain ⟨b⟩ := hβ
    exact ⟨fun z i => w z (b,i), fun z hz =>
      ⟨fun _ _ h => l _ _ _ ⟨by simp,h⟩,fun _ _ => l _ _ _ (by simp [hz])⟩⟩
  obtain ⟨v,hv⟩ := ex
  let p (i) := ∏ z ∈ (univ.erase y), v z i
  let Wy (a) (i) := ∑ b, M b a * w y (b,i)
  let W (z) (j : α × γ) := if z = y then Wy j.1 j.2 else v z j.2
  refine ⟨W,?_,?_⟩
  · rintro z ⟨a,i⟩ ⟨a',i'⟩ k
    by_cases hz : z = y
    · subst z
      obtain rfl : a = a' := by simpa using k.1
      simp only [W, ite_true, Wy]
      refine sum_congr rfl fun b _ => ?_
      rw [l y (b,i) (b,i') ⟨by simp,k.2⟩]
    · simpa [W,hz] using (hv z hz).1 i i' k.2
  have lhs (a i) : ∏ z, W z (a,i) = Wy a i * p i := by
    rw [←mul_prod_erase _ _ (mem_univ y)]
    congr 1
    · simp [W]
    · exact prod_congr rfl (fun z hz => by simp [W,(mem_erase.mp hz).1])
  have rhs (b i) : ∏ z, w z (b,i) = w y (b,i) * p i := by
    rw [←mul_prod_erase _ _ (mem_univ y)]
    congr 1
    exact prod_congr rfl (fun z hz => (hv z (mem_erase.mp hz).1).2 b i)
  congr 1
  funext j
  simp only [pushArray_finsum,finsum_eq_sum_of_fintype,Fintype.sum_prod_type_right,
    lhs,rhs,Wy,act,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : f i = j
  · simp only [ite_eq_left hi]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp [hi]

public theorem Restricts.hide {τ : Tariff K} {x y : Test (X ⊕ Y) K}
    (r : Restricts τ x y) :
    ∀ v ∈ hide y, ∃ u ∈ hide x, Restricts τ u v := by
  classical
  induction r with
  | refl => exact fun v hv => ⟨_,hv,.refl _⟩
  | trans _ _ ih ik =>
    intro v hv
    obtain ⟨u,hu,uv⟩ := ik v hv
    obtain ⟨w,hw,wu⟩ := ih u hu
    exact ⟨w,hw,wu.trans uv⟩
  | @step α β γ _ _ _ z C t M hM =>
    cases z with
    | inr y =>
      exact fun v hv => ⟨v,hide_step_right y C t M hv,.refl _⟩
    | inl a =>
      obtain ⟨δ,_,B,f,h⟩ := C.exists_sees
      have e (a' : Type) :
          (Format.single (.inl a) : Format (X ⊕ Y) a') =
          (Format.single a).map Sum.inl := by
        ext z; cases z <;> simp
      rw [e α,e β]
      intro v hv
      obtain ⟨w,l,rfl⟩ := (mem_hide_mk_prod _ h _ _).mp hv
      refine ⟨_,(mem_hide_mk_prod _ h _ _).mpr ⟨w,l,rfl⟩,?_⟩
      convert Restricts.step a B _ M hM using 2
      funext i
      unfold act Tensor.pushArray
      let := Fintype.ofFinite α
      let := Fintype.ofFinite γ
      simp only [finsum_eq_sum_of_fintype,mul_sum,sum_mul,mul_assoc]
      exact sum_comm

public theorem hide_add {A : Format (X ⊕ Y) α} {t u : α → K} {x}
    (hx : x ∈ hide (mk A (t + u))) :
    ∃ (δ : Type) (_ : Finite δ) (B : Format X δ) (p q : δ → K),
      x = mk B (p + q) ∧ mk B p ∈ hide (mk A t) ∧ mk B q ∈ hide (mk A u) := by
  classical
  obtain ⟨δ,hδ,B,f,h⟩ := A.exists_sees
  obtain ⟨w,l,rfl⟩ := (mem_hide_mk h).mp hx
  refine ⟨δ,hδ,B,_,_,?_,(mem_hide_mk h).mpr ⟨w,l,rfl⟩,(mem_hide_mk h).mpr ⟨w,l,rfl⟩⟩
  congr 1
  funext i
  let := Fintype.ofFinite α
  simp [pushArray,add_mul,finsum_eq_sum_of_fintype,sum_add_distrib]

/-- Collapsing hidden sites to an arbitrary given site suffices to supply
any covector contraction (trivial tariff). -/
public theorem restricts_hide {z : Test (X ⊕ Y) K} {u : Test X K} (hu : u ∈ hide z)
    (x : X) :
    Restricts .trivial (relabel (Sum.elim id fun _ => x) z) u := by
  induction z using Test.ind with | _ A t =>
  obtain ⟨δ,_,B,f,h⟩ := A.exists_sees
  obtain ⟨w,l,rfl⟩ := (mem_hide_mk h).mp hu
  let D := A.map (Sum.elim id fun _ => x)
  have rd : D.Reads B f := fun a _ _ e => (h a ..).mpr (e (.inl a) rfl)
  rw [relabel_mk]
  simp_rw [mul_comm (t _)]
  refine Restricts.trans ?_ (.pushArray rfl rd _)
  refine .weight D x (fun a => ∏ y, w y a)
    (fun _ _ e => prod_congr rfl fun y _ => l _ _ _ (e (.inr y) rfl)) t ?_
  intro a
  by_cases e : ∏ y, w y a = 0
  · simp [e]
  · exact (Tariff.charge_trivial e).le

public theorem mem_hide_inl (x : Test X K) : x ∈ hide (Y := Y) (relabel Sum.inl x) := by
  induction x using Test.ind with | _ A t =>
  have h : (A.map (Sum.inl (β := Y))).Sees A id := by
    intro a i j; simp
  rw [relabel_mk,mem_hide_mk h]
  exact ⟨fun _ _ => 1,by simp,by simp⟩

end OAI.NumberTheory.Langlands.Tensor.Test
