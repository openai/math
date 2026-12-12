module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicLifts

/-!
# Cyclic chart calculation

*Arithmetic estimates* §K2 + *p-adic Schanuel*. See `Schanuel.Register` and the earlier arithmetic estimates for work
on comparing readings via carries. Using GoodChart and DigitRing
ingredients. See also Bilevel.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CyclicCoordinates

open Function
open scoped OAI.NumberTheory.Transcendence.PeriodBounds.Alphabet

section

variable [Digit] {Q X K : Type} [AddCommGroup Q] [AddCommGroup X] [AddCommGroup K]
    (D : CyclicCoordinates Q)

private lemma rebuild (q : Q) : (∑ i, (D.roll q i).val • D.gen i) = q := by
  apply D.roll.injective
  rw [map_sum]
  simp only [map_nsmul, gen, AddEquiv.apply_symm_apply]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
  · intro i _ h
    rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm h), smul_zero]
  · simp

private theorem make {e : X ≃ Q × K} (g : GoodChart e)
    (u : D.Ix → X) (hu : D.Lifts u g.proj) :
    ∃ (e' : X ≃ Q × K) (g' : GoodChart e'),
      g'.incl = g.incl ∧ g'.proj = g.proj ∧ D.Rolls u e' := by
  have key (q : Q) : g.proj (D.sumUp u q) = q := by
    unfold sumUp
    rw [map_sum]
    unfold Lifts at hu
    simp_rw [map_nsmul, hu]
    exact rebuild D q
  let k (q : Q) := (e (D.sumUp u q)).2
  have k0 : k 0 = 0 := by
    simp [k, sumUp, g.zero]
  let t : Equiv.Perm (Q × K) := {
    toFun := fun p => (p.1,p.2 - k p.1)
    invFun := fun p => (p.1,p.2 + k p.1)
    left_inv := fun p => Prod.ext rfl (sub_add_cancel ..)
    right_inv := fun p => Prod.ext rfl (add_sub_cancel_right ..) }
  let e' := e.trans t
  have inc (z : K) : e'.symm (0,z) = e.symm (0,z) := by
    change e.symm (0,z + k 0) = _
    rw [k0, add_zero]
  have g' : GoodChart e' := by
    constructor
    · change ((e 0).1,(e 0).2-k (e 0).1) = _
      simp [g.zero, k0]
    · exact g.add
    · intro x z
      rw [inc]
      change (e _).2-k (e _).1 = (e x).2-k (e x).1 + z
      rw [g.translate, g.add, e.apply_symm_apply]
      dsimp only
      rw [add_zero]
      abel
  refine ⟨e', g', AddMonoidHom.ext inc, AddMonoidHom.ext fun _ => rfl, ?_⟩
  intro q
  change e.symm (q,0+k q) = _
  apply e.injective
  rw [zero_add, e.apply_symm_apply]
  exact Prod.ext (key q).symm rfl

private lemma roll_add (u : D.Ix → X) (a b : Q) :
    D.sumUp u a + D.sumUp u b =
      D.sumUp u (a+b) + D.tip u (D.bits a b) := by
  unfold sumUp tip
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul, bits, map_add, Pi.add_apply]
  by_cases eq : (D.roll a i + D.roll b i).val = (D.roll a i).val + (D.roll b i).val
  · rw [ite_eq_right (by simp [eq]),eq,add_zero]
  · rw [ite_eq_left (by simpa using eq), ← add_smul,
      (DigitRing.val_carry ..).resolve_left eq]

private theorem volume {e : X ≃ Q × K} (g : GoodChart e)
    (u : D.Ix → X) (hu : D.Rolls u e) : D.Formula u e g := by
  let k (x : X) := (e x).2
  have expand (x : X) :
      D.sumUp u (g.proj x) + g.incl (k x) = x := by
    rw [← hu, g.incl_apply, ← g.split]
    exact e.symm_apply_apply _
  have he (x y : X) :
      e (x+y) - e x - e y = e (D.tip u (D.bits (g.proj x) (g.proj y))) := by
    have t : g.incl (k (x+y) - k x - k y) = D.tip u (D.bits (g.proj x) (g.proj y)) := by
      rw [map_sub, map_sub]
      have a := expand (x+y)
      rw [map_add] at a
      -- linear combination
      grind [expand x, expand y, roll_add D u (g.proj x) (g.proj y)]
    rw [← t, g.incl_apply, e.apply_symm_apply]
    refine Prod.ext ?_ rfl
    simp [g.add]
  refine ⟨he, fun x y => ?_, ?_⟩
  · rw [← he, sub_add_cancel]
    abel
  · let c (v : D.Ix → Bool) := e (D.tip u v)
    have h : carrySet e ⊆ Set.range c := by
      rintro _ ⟨⟨x,y⟩,rfl⟩
      exact ⟨_, (he x y).symm⟩
    refine (Set.ncard_le_ncard h (Set.finite_range _)).trans ?_
    rw [← Nat.card_coe_set_eq]
    let cut v : Set.range c := ⟨c v, Set.mem_range_self v⟩
    have surj : Surjective cut := by
      rintro ⟨_,v,rfl⟩
      exact ⟨v,rfl⟩
    refine (Nat.card_le_card_of_surjective _ surj).trans ?_
    simp [size, Nat.card_eq_fintype_card]

end

section

private lemma woven {X Y : Type} (s : X × X → Y)
    (back : X → Y → X) (h : ∀ x y, s (x, back x y) = y)
    (k : ∀ x z, back x (s (x,z)) = z) :
    Woven s where
  pair := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun p => (p.2, back p.2 p.1), ?_, ?_⟩
    · exact fun p => Prod.ext rfl (k p.1 p.2)
    · exact fun p => Prod.ext (h _ _) rfl
  card y := by
    apply Nat.card_congr
    exact {
      toFun p := p.1.1
      invFun x := ⟨(x, back x y), h x y⟩
      left_inv p := Subtype.ext (Prod.ext rfl (by
        change back p.val.1 y = p.val.2
        exact (congrArg (back p.val.1) p.property.symm).trans (k ..)))
      right_inv _ := rfl }

private lemma spillAux [Digit] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Alphabet X] (f : X ≃ Y) : CarryBound f := by
  have s (p) : debt f p ∈ carrySet f := by
    refine ⟨(p.1,p.2-p.1), ?_⟩
    change f (p.1 + (p.2-p.1)) - f p.1 - f (p.2-p.1) = _
    rw [add_sub_cancel]
    rfl
  refine ⟨?_, ?_, s, ?_, ?_, ?_⟩
  · exact woven _ (fun x y => f.symm y + x) (by simp [left]) (by simp [left])
  · exact woven _ (fun x y => f.symm (y + f x)) (by simp [right]) (by simp [right])
  · let c p : carrySet f := ⟨_, s p⟩
    have h : Refines c (debt f) := fun _ _ he => congrArg Subtype.val he
    let := (show (carrySet f).Finite from Set.finite_range _).fintype
    exact (shannon_mono h).trans (shannon_le_target c)

  · refine sub_le_iff_le_add'.mpr ((shannon_mono ?_).trans (shannon_pair_le ..))
    intro a b he
    obtain ⟨l,d⟩ := Prod.mk.inj he
    rw [debt, debt, l] at d
    exact Prod.ext l (sub_left_injective d)
  · refine sub_le_iff_le_add'.mpr ((shannon_mono ?_).trans (shannon_pair_le ..))
    intro a b he
    obtain ⟨r,d⟩ := Prod.mk.inj he
    rw [debt, debt, r] at d
    exact Prod.ext (sub_right_injective d) r

end

public theorem Claims.of_prerequisites : Claims where
  lifts _ _ hp := Classical.skolem.mp fun _ => hp _
  forms D _ g u hu := make D g u hu
  formula D _ g u hu := volume D g u hu
  spill f := spillAux f
  size_bound f _ h := by
    have hf : (carrySet f).Finite := Set.finite_range _
    have hp := (Set.ncard_pos hf).mpr (show (carrySet f).Nonempty from Set.range_nonempty _)
    unfold width
    rw [Nat.card_coe_set_eq, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h

end OAI.NumberTheory.Transcendence.PeriodBounds.CyclicCoordinates
