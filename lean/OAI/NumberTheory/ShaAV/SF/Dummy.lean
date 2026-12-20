module

public import OAI.NumberTheory.ShaAV.SF.Layout

/-!
# Dummy register

At branches not fixing the ground field the desired switch movement need not have a
geometric realization. Instead of truncating to score zero (which could affect
the costs through arithmetic separation), key the test to this dummy register
rather than the signal register. This is just one more possible permutation
gate; safe, and costing no extra.

Compared to a permutation of the signal register, we lose its signal at
this branch; on the other hand we are insensitive there to arbitrary shifts
of the signal register. See activation for the exact estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.LayoutV

variable {u : ParamV} {M : Type} (l : LayoutV u M)

/-- Spare register disjoint from both the output register and marker. -/
def dummy : Reg u.Γ := (Reg.exists_disjoint l.y.card_eq l.bits).choose

lemma dummy_disjoint : Disjoint l.dummy.bits l.bits :=
  (Reg.exists_disjoint l.y.card_eq l.bits).choose_spec

lemma dummy_disjoint_y : Disjoint l.dummy.bits l.y.bits :=
  l.dummy_disjoint.mono_right (Finset.subset_union_left)

lemma dummy_disjoint_mark : Disjoint l.dummy.bits l.mark.bits :=
  l.dummy_disjoint.mono_right (Finset.subset_union_right)

/-- Layout with spare register as output. -/
def spare : LayoutV u M := ⟨l.dummy, l.mark, l.dummy_disjoint_mark⟩

lemma spare_disjoint_y : Disjoint l.spare.bits l.y.bits :=
  Finset.disjoint_union_left.mpr ⟨l.dummy_disjoint_y, l.disj.symm⟩

/-- The permutation used at an inactive branch: exchange active and spare outputs. -/
def dummyGate : Gate :=
  (l.dummy.prod l.y l.dummy_disjoint_y).gate (Equiv.prodComm _ _)

@[simp] lemma inv_dummyGate : l.dummyGate⁻¹ = l.dummyGate := by
  rw [dummyGate, ← map_inv]; rfl

lemma dummyGate_eq (x : TapeBits) :
    l.dummyGate x = l.dummy.put (l.y.put x (l.dummy x)) (l.y x) := by
  rw [dummyGate, Reg.gate_eq, Reg.prod_put]
  rfl

@[simp] lemma mark_dummyGate (x : TapeBits) : l.mark (l.dummyGate x) = l.mark x := by
  rw [dummyGate_eq, Reg.put_disjoint _ l.dummy_disjoint_mark.symm,
    Reg.put_disjoint _ l.disj.symm]

@[simp] lemma y_dummyGate (x : TapeBits) : l.y (l.dummyGate x) = l.dummy x := by
  rw [dummyGate_eq, Reg.put_disjoint _ l.dummy_disjoint_y.symm, Reg.put_apply]

@[simp] lemma dummy_dummyGate (x : TapeBits) : l.dummy (l.dummyGate x) = l.y x := by
  rw [dummyGate_eq, Reg.put_apply]

lemma dummyGate_out (x : TapeBits) {i} (d : i ∉ l.dummy.bits) (y : i ∉ l.y.bits) :
    l.dummyGate x i = x i := by
  rw [dummyGate_eq, Reg.put_out _ _ _ d, Reg.put_out _ _ _ y]

/-- Through the exchange, a shift acts on spare and marker bits. -/
lemma shift_dummyGate (f : M → u.Γ) :
    l.shift f * l.dummyGate = l.dummyGate * l.spare.shift f := by
  refine Gate.ext fun x => (l.dummy.prod l.y l.dummy_disjoint_y).eq_of_eq_and_out ?_ ?_
  · rw [Gate.mul_apply, Gate.mul_apply, Reg.prod_apply, Reg.prod_apply,
      y_shift, y_dummyGate, mark_dummyGate, y_dummyGate, dummy_dummyGate,
      l.shift_eq, Reg.put_disjoint _ l.dummy_disjoint_y, dummy_dummyGate,
      l.spare.shift_eq]
    dsimp only [spare]
    rw [Reg.put_disjoint _ l.dummy_disjoint_y.symm, Reg.put_apply]
  · intro i hi
    rw [Reg.prod_bits, Finset.mem_union, not_or] at hi
    rw [Gate.mul_apply, Gate.mul_apply, l.shift_out f _ hi.2,
      dummyGate_out _ _ hi.1 hi.2, dummyGate_out _ _ hi.1 hi.2,
      l.spare.shift_out f _ hi.1]

end OAI.NumberTheory.ShaFiniteness.LayoutV
