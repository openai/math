module

public import OAI.NumberTheory.ShaFiniteness.Flags.Reading

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Rare

open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X] (m : Meter X)
variable {P R C : Type*} {x y : TapeBits → P} {r : TapeBits → R} {c : TapeBits → C}

private lemma recoded (q : Reg P) (g : Gate) (e : ∀ w, x (g w) = q w) :
    m.read x = gateAct m.action g (m.dial (ones q.bits)) := by
  have e' : x = fun w => q (g⁻¹ w) := funext fun w => by rw [← e]; simp
  exact m.read_eq (e'.symm ▸ q.balanced.gate g⁻¹) (q.presents e)

set_option backward.isDefEq.respectTransparency false in
/-- Recover from two enriched readings. -/
lemma dist_payload (h : Balanced (fun w => (x w, r w, c w)))
    (p : Equiv.Perm (P × R × C))
    (ep : ∀ w, (y w, r w, c w) = p (x w, r w, c w)) :
    dist (m.read x) (m.read y) ≤
      dist (m.read (fun w => (x w, r w))) (m.read (fun w => (y w, r w))) +
      dist (m.read (fun w => (x w, c w))) (m.read (fun w => (y w, c w))) := by
  obtain ⟨b,-⟩ := h.snd.fst.exists_reg_fresh ∅
  obtain ⟨d,hdb⟩ := h.snd.snd.exists_reg_fresh b.bits
  obtain ⟨a,ha⟩ := h.fst.exists_reg_fresh (b.bits ∪ d.bits)
  obtain ⟨hb,hd⟩ := Finset.disjoint_union_right.mp ha
  let q := a.prod (b.prod d hdb.symm) ha
  let z := m.dial (-ones q.bits)
  have recover (v : TapeBits → P) (g : Gate)
      (e : ∀ w, (v (g w), r (g w), c (g w)) = q w) :
      m.read v = cadd
        (cadd (m.read (fun w => (v w, r w))) (m.read (fun w => (v w, c w))))
        (gateAct m.action g z) := by
    rw [recoded m a g (fun w => congrArg Prod.fst (e w)),
      recoded m (a.prod b hb) g (fun w => congrArg (fun t => (t.1, t.2.1)) (e w)),
      recoded m (a.prod d hd) g (fun w => congrArg (fun t => (t.1, t.2.2)) (e w)),
      ← gateAct_cadd, ← gateAct_cadd]
    simp only [z, q, ← m.dial_add, Reg.prod_bits, ones_union hb, ones_union hd,
      ones_union ha, ones_union hdb.symm]
    apply congrArg
    apply congrArg
    abel
  obtain ⟨g,hg⟩ := h.exists_gate q.balanced
  let k := q.gate p.symm
  have hy (w) : (y ((g*k) w), r ((g*k) w), c ((g*k) w)) = q w := by
    rw [ep, Gate.mul_apply, hg (k w)]
    simp [k]
  have hz : gateAct m.action k z = z := by
    apply m.neg
    intro x y
    unfold Agree
    refine forall₂_congr fun i hi => ?_
    rw [(q.gate_on _).out _ hi, (q.gate_on _).out _ hi]
  rw [recover _ _ hg, recover _ _ hy, gateAct_mul, hz]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, add_zero]
  exact dist_cadd_le ..

lemma dist_involution (hx : Balanced x) (hy : Balanced y)
    (f : P → P) (i : Function.Involutive f) (n : ∀ a, a ≠ f a)
    (h : ∀ w, y w = x w ∨ y w = f (x w)) :
    dist (m.read x) (m.read y) ≤ 2 * √(rate X) := by
  let q a := ({a, f a} : Set P)
  let p a : Set.range q := ⟨q a, a, rfl⟩
  have fp a : p (f a) = p a := by simp [p, q, i a, Set.pair_comm]
  have card (s : Set.range q) : Nat.card {a // p a = s} = 2 := by
    obtain ⟨_,b,rfl⟩ := s
    have e : {a | p a = p b} = {b, f b} := by
      ext a
      constructor
      · intro (eq : p a = p b)
        show a ∈ (p b).val
        rw [← eq]
        exact Or.inl rfl
      · rintro (rfl|rfl)
        · exact Eq.refl _
        · exact fp b
    change Nat.card ↥{a | p a = p b} = 2
    rw [e]
    simp [n]
  have est {z} (hz : Balanced z) :
      dist (m.read z) (m.read (fun w => p (z w))) ≤ √(rate X) := by
    have hp := hz.map p (by simp [card])
    apply Real.le_sqrt_of_sq_le
    rw [m.dist_read_sq hz hp (fun _ _ => congrArg p),
      ← hz.fiber_card hp (p (z default)), card, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hp.card_pos.ne'), add_sub_cancel_right]
    exact mul_le_of_le_one_right rate_nonneg
      ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  rw [two_mul]
  refine (dist_triangle ..).trans (add_le_add (est hx) ?_)
  have e : (fun w => p (x w)) = (fun w => p (y w)) := by
    funext w
    rcases h w with e|e <;> simp [e, fp]
  rw [dist_comm, e]
  exact est hy

end OAI.NumberTheory.ShaFiniteness.Rare
