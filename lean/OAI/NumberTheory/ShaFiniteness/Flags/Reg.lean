module

public import OAI.NumberTheory.ShaFiniteness.Flags.Bits

/-!
# Registers and their gates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Reg
variable {α β : Type*} (r : Reg α)

theorem eq_iff {x y : TapeBits} : r x = r y ↔ Agree r.bits x y :=
  ⟨fun e i hi => congrFun (r.code.injective e) ⟨i, hi⟩, fun h => r.dep h⟩

/-- Write to this register. -/
def put (w : TapeBits) (a : α) : TapeBits :=
  fun i => if h : i ∈ r.bits then r.code.symm a ⟨i,h⟩ else w i

@[simp] theorem put_apply (w : TapeBits) (a : α) : r (r.put w a) = a := by
  apply r.code.eq_symm_apply.mp
  funext i
  exact dite_eq_left i.property

theorem put_out (w : TapeBits) (a : α) {i : ℕ} (hi : i ∉ r.bits) : r.put w a i = w i :=
  dite_eq_right hi

theorem eq_of_eq_and_out {x y : TapeBits} (e : r x = r y)
    (out : ∀ i ∉ r.bits, x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ r.bits
  · exact r.eq_iff.mp e i hi
  · exact out i hi

@[simp] theorem put_self (w : TapeBits) : r.put w (r w) = w :=
  r.eq_of_eq_and_out (r.put_apply ..) (fun _ h => r.put_out _ _ h)

@[simp] theorem put_put (w : TapeBits) (a b : α) :
    r.put (r.put w a) b = r.put w b := by
  apply r.eq_of_eq_and_out (by simp)
  intro i hi
  simp [put_out, hi]

theorem put_disjoint {s : Reg β} (h : Disjoint r.bits s.bits) (w : TapeBits) (b : β) :
    r (s.put w b) = r w :=
  r.dep (fun _ hi => s.put_out _ _ (Finset.disjoint_left.mp h hi))

theorem surjective : Function.Surjective r :=
  fun a => ⟨_, r.put_apply (fun _ => false) a⟩

include r in
theorem finite : Finite α := Finite.of_equiv _ r.code

theorem card_eq : Nat.card α = 2 ^ r.bits.card := by
  rw [← Nat.card_congr r.code, Nat.card_fun]
  simp

theorem isLocal : Local r := ⟨_, r.dep⟩

theorem bits_subset {I : Set ℕ} (h : DependsOn r I) : ↑r.bits ⊆ I := by
  classical
  let x : TapeBits := fun _ => false
  let y : TapeBits := fun i => if i ∈ I then false else true
  have h' : r x = r y := h (fun _ hi => (ite_eq_left hi).symm)
  intro i hi
  simpa [x, y] using (r.eq_iff.mp h' i hi).symm

@[ext] theorem ext {r s : Reg α} (h : ∀ w, r w = s w) : r = s := by
  have hb : r.bits = s.bits := Finset.coe_injective (Set.Subset.antisymm
    (r.bits_subset (funext h ▸ s.dep))
    (s.bits_subset ((funext h).symm ▸ r.dep)))
  obtain ⟨b, c⟩ := r
  obtain ⟨d, k⟩ := s
  change b = d at hb
  subst d
  congr
  apply Equiv.ext; intro x
  have e : (fun i : b => truncBits x i) = x := funext fun i => dite_eq_left i.property
  rw [← e]
  exact h _

theorem based (f : α → α) : Based (fun w => r.put w (f (r w))) r.bits where
  out w _ hi := r.put_out w _ hi
  agree x y h := r.eq_iff.mp (by rw [put_apply, put_apply, r.eq_iff.mpr h])

/-- Apply a permutation in situ. -/
def gate : Equiv.Perm α →* Gate where
  toFun g :=
    { perm :=
        { toFun := fun w => r.put w (g (r w))
          invFun := fun w => r.put w (g.symm (r w))
          left_inv := fun w => by simp
          right_inv := fun w => by simp }
      finite := ⟨_, r.based g⟩ }
  map_one' := Gate.ext fun w => r.put_self w
  map_mul' g h := Gate.ext fun w => by
    change _ = r.put (r.put w (h (r w))) (g (r (r.put w (h (r w)))))
    rw [put_put, put_apply]
    rfl

theorem gate_eq (g : Equiv.Perm α) (w : TapeBits) : r.gate g w = r.put w (g (r w)) := rfl

theorem gate_on (g : Equiv.Perm α) : (r.gate g).On r.bits := r.based g

@[simp] theorem gate_apply (g : Equiv.Perm α) (w : TapeBits) : r (r.gate g w) = g (r w) :=
  r.put_apply ..

@[simp] theorem gate_inv_apply (g : Equiv.Perm α) (w : TapeBits) :
    r ((r.gate g)⁻¹ w) = g⁻¹ (r w) := r.put_apply ..

/-- Register on the given set of bits, reading them out directly. -/
def raw (I : Finset ℕ) : Reg (I → Bool) := ⟨I, Equiv.refl _⟩

@[simp] theorem raw_bits (I : Finset ℕ) : (raw I).bits = I := rfl

@[simp] theorem raw_apply (I : Finset ℕ) (w : TapeBits) :
    raw I w = (fun i : I => w i) := rfl

def relabel (e : α ≃ β) : Reg β := ⟨r.bits, r.code.trans e⟩

@[simp] theorem relabel_bits (e : α ≃ β) : (r.relabel e).bits = r.bits := rfl

@[simp] theorem relabel_apply (e : α ≃ β) (w : TapeBits) : r.relabel e w = e (r w) := rfl

def bit (i : ℕ) : Reg Bool := (raw {i}).relabel (Equiv.funUnique _ _)

@[simp] theorem bit_bits (i : ℕ) : (bit i).bits = {i} := rfl

@[simp] theorem bit_apply (i : ℕ) (w : TapeBits) : bit i w = w i := rfl

/-- Renaming addresses. -/
def rename (e : ℕ ↪ ℕ) : Reg α :=
  let f : r.bits ≃ (r.bits.map e : Finset ℕ) :=
    (Equiv.Set.image _ _ e.injective).trans (Set.equivOfEq (Finset.coe_map ..).symm)
  ⟨_, (Equiv.arrowCongr f.symm (Equiv.refl Bool)).trans r.code⟩

@[simp] theorem rename_bits (e : ℕ ↪ ℕ) : (r.rename e).bits = r.bits.map e := rfl

@[simp] theorem rename_apply (e : ℕ ↪ ℕ) (w : TapeBits) :
    r.rename e w = r (w ∘ e) := rfl

variable (s : Reg β)

def prod (h : Disjoint r.bits s.bits) : Reg (α × β) :=
  let f : (r.bits ∪ s.bits : Finset ℕ) ≃ (r.bits ⊕ s.bits) :=
    (Set.equivOfEq (Finset.coe_union ..)).trans (Equiv.Set.union (Finset.disjoint_coe.mpr h))
  ⟨_, (Equiv.arrowCongr f (Equiv.refl Bool)).trans <|
      (Equiv.sumArrowEquivProdArrow ..).trans <|
      Equiv.prodCongr r.code s.code⟩

@[simp] theorem prod_bits (h : Disjoint r.bits s.bits) :
    (r.prod s h).bits = r.bits ∪ s.bits := rfl

@[simp] theorem prod_apply (h : Disjoint r.bits s.bits) (w : TapeBits) :
    r.prod s h w = (r w, s w) := rfl

theorem prod_put (h : Disjoint r.bits s.bits) (w : TapeBits) (a : α × β) :
    (r.prod s h).put w a = r.put (s.put w a.2) a.1 := by
  apply (r.prod s h).eq_of_eq_and_out
  · rw [put_apply, prod_apply, put_apply, s.put_disjoint h.symm, put_apply]
  · intro i hi; rw [put_out _ _ _ hi]
    simp only [prod_bits, Finset.mem_union, not_or] at hi
    rw [put_out _ _ _ hi.1, put_out _ _ _ hi.2]

section
variable {ι : Type*} [Fintype ι] {γ : ι → Type*} (q : ∀ i, Reg (γ i))
  (h : Pairwise (fun i j => Disjoint (q i).bits (q j).bits))

include h in
def pi : Reg (∀ i, γ i) :=
  let f : ((i : ι) × (q i).bits) ≃ ↥(Finset.univ.biUnion fun i => (q i).bits) :=
    Equiv.ofBijective (fun p => ⟨p.2, Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, p.2.prop⟩⟩) <| by
      constructor
      · rintro ⟨i, x⟩ ⟨j, y⟩ e
        have e' : x.val = y.val := by exact (congrArg Subtype.val e)
        have hij : i = j := by
          by_contra ne
          exact (Finset.disjoint_left.mp (h ne) x.prop) (e'.symm ▸ y.prop)
        subst j
        cases Subtype.ext e'
        rfl
      · rintro ⟨z, hz⟩
        obtain ⟨i,-,hi⟩ := Finset.mem_biUnion.mp hz
        exact ⟨⟨i, z, hi⟩, rfl⟩
  ⟨_, (Equiv.arrowCongr f.symm (Equiv.refl Bool)).trans <|
      (Equiv.piCurry _).trans <|
      Equiv.piCongrRight (fun i => (q i).code)⟩

@[simp] theorem pi_bits : (pi q h).bits = Finset.univ.biUnion fun i => (q i).bits := rfl

@[simp] theorem pi_apply (w : TapeBits) : pi q h w = (fun i => q i w) := rfl

end

theorem exists_bits (I : Finset ℕ) (h : Nat.card α = 2 ^ I.card) :
    ∃ r : Reg α, r.bits = I := by
  have : 0 < Nat.card α := h.symm ▸ Nat.two_pow_pos _
  have := (Nat.card_pos_iff.mp this).2
  obtain ⟨e⟩ := Finite.card_eq.mp ((raw I).card_eq.trans h.symm)
  exact ⟨⟨I,e⟩,rfl⟩

theorem exists_subset {n : ℕ} (h : Nat.card α = 2 ^ n) {I : Set ℕ} (hI : I.Infinite) :
    ∃ r : Reg α, ↑r.bits ⊆ I := by
  obtain ⟨J, sub, rfl⟩ := hI.exists_subset_card_eq n
  obtain ⟨r,rfl⟩ := exists_bits J h
  exact ⟨r, sub⟩

theorem exists_disjoint {n : ℕ} (h : Nat.card α = 2 ^ n) (I : Finset ℕ) :
    ∃ r : Reg α, Disjoint r.bits I := by
  obtain ⟨r, hr⟩ := exists_subset h I.finite_toSet.infinite_compl
  exact ⟨r, Finset.disjoint_left.mpr (fun _ hi => hr hi)⟩

end Reg
end OAI.NumberTheory.ShaFiniteness
