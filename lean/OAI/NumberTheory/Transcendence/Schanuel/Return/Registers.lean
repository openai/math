module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.GaussianGL
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates

/-!
# Rotors on label registers

Exact permutation action on dyadic twins (pairs of slots), formulas,
commutation with horizontal action on slots; and rounding of Gaussian
matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Matrix

namespace Line

variable {n : ℕ}

/-- Gaussian integer to line (integer representatives modulo). -/
def wrapG (n : ℕ) : GaussianInt →+ Line n where
  toFun z := (z.re, z.im)
  map_zero' := by simp
  map_add' _ _ := Prod.ext (by simp) (by simp)

theorem wrapG_apply (z : GaussianInt) : wrapG n z = ((z.re : Bits n), (z.im : Bits n)) := rfl

theorem rd_toComplex (z : GaussianInt) :
    rd n (GaussianInt.toComplex z) = wrapG n z := by
  cases z; simp [rd, wrapG_apply]

theorem actG_wrapG (z w : GaussianInt) :
    actG z (wrapG n w) = wrapG n (z*w) := by
  simp [actG_apply, wrapG_apply]
  constructor <;> ring

def valueG (x : Line n) : GaussianInt := ⟨x.1.val, x.2.val⟩

theorem toComplex_valueG (x : Line n) : GaussianInt.toComplex (valueG x) = value x := by
  apply Complex.ext <;> simp [valueG, value]

@[simp] theorem wrapG_valueG (x : Line n) : wrapG n (valueG x) = x := by
  rw [← rd_toComplex, toComplex_valueG, rd_value]

theorem actG_neg (z : GaussianInt) (x : Line n) : actG (-z) x = -actG z x := by
  rw [eq_neg_iff_add_eq_zero, ← actG_add, neg_add_cancel, actG_zero]

end Line

theorem ComplexDigits.round_Gaussian {n : ℕ} {α β : Type} [Fintype β]
    (M : Matrix α β GaussianInt) (x : ComplexDigits n β) :
    round (M.map GaussianInt.toComplex) x = actG M x := by
  funext i
  simp only [round_apply, Matrix.map_apply, ← Line.toComplex_valueG, ← map_mul, ← map_sum]
  rw [Line.rd_toComplex, map_sum]
  simp only [← Line.actG_wrapG, Line.wrapG_valueG, actG_apply]

namespace Return

variable {n : ℕ} {α β : Type}

/-- Like `spin`, but just requiring finiteness. -/
def rotorAct (n : ℕ) (α : Type) [Finite α] :
    GaussianGL →* Equiv.Perm (ComplexDigits n (α ⊕ α)) := by
  classical
  letI := Fintype.ofFinite α
  exact spin n α

theorem rotorAct_eq [Fintype α] [DecidableEq α] :
    rotorAct n α = spin n α := by
  unfold rotorAct
  congr 1 <;> exact Subsingleton.elim _ _

variable [Finite α] [Finite β]

def rotorAdd (n : ℕ) (α : Type) [Finite α] (g : GaussianGL) :
    ComplexDigits n (α ⊕ α) ≃+ ComplexDigits n (α ⊕ α) where
  toEquiv := rotorAct n α g
  map_add' x y := by
    classical
    let := Fintype.ofFinite α
    change rotorAct n α g (x+y) = rotorAct n α g x + rotorAct n α g y
    rw [rotorAct_eq]
    simp only [spin_apply, map_add]

@[simp] theorem rotorAdd_apply (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    rotorAdd n α g x = rotorAct n α g x := rfl

theorem rotorAdd_toEquiv (g : GaussianGL) :
    (rotorAdd n α g).toEquiv = rotorAct n α g := rfl

theorem rotorAct_inl (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α g x (.inl i) =
    Line.actG (g.1 0 0) (x (.inl i)) + Line.actG (g.1 0 1) (x (.inr i)) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq, spin_inl]

theorem rotorAct_inr (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α g x (.inr i) =
    Line.actG (g.1 1 0) (x (.inl i)) + Line.actG (g.1 1 1) (x (.inr i)) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq, spin_inr]

theorem rotorAct_map {m : ℕ} (f : Bits n →+ Bits m) (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    (fun i => Prod.map f f (rotorAct n α g x i)) =
    rotorAct m α g (fun i => Prod.map f f (x i)) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq, rotorAct_eq, spin_map]

theorem rotorAct_precomp (g : GaussianGL) (f : β → α) (x : ComplexDigits n (α ⊕ α)) :
    rotorAct n α g x ∘ Sum.map f f = rotorAct n β g (x ∘ Sum.map f f) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [rotorAct_eq, rotorAct_eq, spin_precomp]

theorem rotorAct_reindex (g : GaussianGL) (e : α ≃ β) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.reindex n (e.sumCongr e) (rotorAct n α g x) =
      rotorAct n β g (ComplexDigits.reindex n (e.sumCongr e) x) :=
  rotorAct_precomp g e.symm x

namespace Twin

/-- Slot shuffle for pairing twins: reorder
`(α₀,α₁,β₀,β₁)` to `(α₀,β₀,α₁,β₁)`. -/
def shuffle (α β : Type) : (α ⊕ α) ⊕ β ⊕ β ≃ (α ⊕ β) ⊕ α ⊕ β :=
  Equiv.sumSumSumComm ..

/-- Paired twin labels. -/
def binary (n : ℕ) (α β : Type) :
    (ComplexDigits n (α ⊕ α) × ComplexDigits n (β ⊕ β)) ≃+ ComplexDigits n ((α ⊕ β) ⊕ α ⊕ β) :=
  (ComplexDigits.binary ..).symm.trans (ComplexDigits.reindex _ (shuffle ..))

omit [Finite α] [Finite β] in
theorem binary_symm_apply (x : ComplexDigits n ((α ⊕ β) ⊕ α ⊕ β)) :
    (binary n α β).symm x =
    (x ∘ Sum.map Sum.inl Sum.inl, x ∘ Sum.map Sum.inr Sum.inr) :=
  Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl)
    (funext fun | .inl _ => rfl | .inr _ => rfl)

theorem binary_rotor (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (y : ComplexDigits n (β ⊕ β)) :
    binary n α β (rotorAct n α g x, rotorAct n β g y) =
      rotorAct n (α ⊕ β) g (binary n α β (x,y)) := by
  apply (binary ..).symm.injective
  rw [AddEquiv.symm_apply_apply, binary_symm_apply, rotorAct_precomp, rotorAct_precomp]
  have h := (binary n α β).symm_apply_apply (x,y)
  rw [binary_symm_apply, Prod.mk.injEq] at h
  rw [h.1, h.2]

/-- Horizontal label action on both parts of a twin. -/
def both {α : Type} (σ : Equiv.Perm (ComplexDigits n α)) : Equiv.Perm (ComplexDigits n (α ⊕ α)) :=
  (ComplexDigits.binary _ _ _).toEquiv.trans ((σ.prodCongr σ).trans (ComplexDigits.binary ..).symm.toEquiv)

omit [Finite α] in
theorem binary_both (σ : Equiv.Perm (ComplexDigits n α)) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.binary n α α (both σ x) =
      (σ (ComplexDigits.binary n α α x).1, σ (ComplexDigits.binary n α α x).2) :=
  (ComplexDigits.binary n α α).apply_symm_apply _

omit [Finite α] in
theorem both_permG [Fintype α] [DecidableEq α]
    (M : GL α GaussianInt) (x : ComplexDigits n (α ⊕ α)) :
    both (ComplexDigits.permG n α M) x = ComplexDigits.actG (fromBlocks M.1 0 0 M.1) x := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (ComplexDigits.binary n α α).symm.surjective x
  apply (ComplexDigits.binary n α α).injective
  rw [binary_both, AddEquiv.apply_symm_apply, ComplexDigits.binary_symm_apply, ComplexDigits.actG_four,
    ComplexDigits.actG_zero, ComplexDigits.actG_zero, add_zero, zero_add]
  rfl

theorem rotor_both_permG {α : Type} [Fintype α] [DecidableEq α] (g : GaussianGL)
    (M : GL α GaussianInt) (x : ComplexDigits n (α ⊕ α)) :
    rotorAct n α g (both (ComplexDigits.permG n α M) x) =
      both (ComplexDigits.permG n α M) (rotorAct n α g x) := by
  rw [rotorAct_eq, both_permG, both_permG, spin_apply, spin_apply,
    ← ComplexDigits.actG_mul, ← ComplexDigits.actG_mul, mat_interchange]

theorem rotor_both (g h : GaussianGL) (x : ComplexDigits n ((α ⊕ α) ⊕ α ⊕ α)) :
    rotorAct n (α ⊕ α) g (both (rotorAct n α h) x) =
      both (rotorAct n α h) (rotorAct n (α ⊕ α) g x) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq (α := α)]
  exact rotor_both_permG g (Twin.gl α h) x

end Twin

/-- The Gaussian unit i. -/
def imag : GaussianIntˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := by decide
  inv_val := by decide

def phase (u v : GaussianIntˣ) : GaussianGL where
  val := diagonal ![(u:GaussianInt), (v:GaussianInt)]
  inv := diagonal ![(↑u⁻¹:GaussianInt), (↑v⁻¹:GaussianInt)]
  val_inv := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp

end Return

namespace ComplexDigits
variable {n : ℕ} {α : Type}

def slotG (n : ℕ) (α : Type) : GaussianInt →+ (ComplexDigits n α →+ ComplexDigits n α) where
  toFun z :=
    { toFun := fun x i => Line.actG z (x i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  map_zero' := AddMonoidHom.ext fun _ => funext fun _ => Line.actG_zero _
  map_add' := fun _ _ => AddMonoidHom.ext fun _ => funext fun _ => Line.actG_add ..

theorem slotG_apply (z : GaussianInt) (x : ComplexDigits n α) (i : α) :
    slotG n α z x i = Line.actG z (x i) := rfl

theorem actG_scalar_eq [Fintype α] [DecidableEq α] (z : GaussianInt) :
    actG (scalar α z) = slotG n α z :=
  AddMonoidHom.ext fun _ => funext fun _ => actG_scalar ..

theorem slotG_mul (z w : GaussianInt) (x : ComplexDigits n α) :
    slotG n α (z*w) x = slotG n α z (slotG n α w x) :=
  funext fun _ => Line.actG_mul ..

@[simp] theorem slotG_one (x : ComplexDigits n α) : slotG n α 1 x = x :=
  funext fun _ => Line.actG_one _

def slotPhase (n : ℕ) (α : Type) (u : GaussianIntˣ) : ComplexDigits n α ≃+ ComplexDigits n α where
  toFun := slotG n α u
  invFun := slotG n α ↑u⁻¹
  map_add' := map_add _
  left_inv x := by rw [← slotG_mul]; simp
  right_inv x := by rw [← slotG_mul]; simp

theorem slotPhase_apply (u : GaussianIntˣ) (x : ComplexDigits n α) :
    slotPhase n α u x = slotG n α u x := rfl

@[simp] theorem slotPhase_symm (u : GaussianIntˣ) :
    (slotPhase n α u).symm = slotPhase n α u⁻¹ :=
  AddEquiv.ext fun _ => rfl

@[simp] theorem slotPhase_one (x : ComplexDigits n α) : slotPhase n α 1 x = x := slotG_one x

theorem slotPhase_neg_one (x : ComplexDigits n α) : slotPhase n α (-1) x = -x := by
  simp [slotPhase_apply]

theorem slotG_imag (x : ComplexDigits n α) (i : α) :
    slotG n α Return.imag x i = (-(x i).2, (x i).1) := by
  simp [Return.imag, slotG_apply, Line.actG_apply]

end ComplexDigits

namespace Return
variable {n : ℕ} {α : Type} [Finite α]

theorem rotorAct_phase_inl (u v : GaussianIntˣ) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α (phase u v) x (.inl i) = Line.actG u (x (.inl i)) := by
  simp [rotorAct_inl, phase]

theorem rotorAct_phase_inr (u v : GaussianIntˣ) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α (phase u v) x (.inr i) = Line.actG v (x (.inr i)) := by
  simp [rotorAct_inr, phase]

theorem binary_phase (u v : GaussianIntˣ) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.binary n α α (rotorAct n α (phase u v) x)
    = Prod.map (ComplexDigits.slotPhase _ _ u) (ComplexDigits.slotPhase _ _ v) (ComplexDigits.binary n α α x) :=
  Prod.ext (funext (rotorAct_phase_inl u v x)) (funext (rotorAct_phase_inr u v x))

theorem rotorAdd_phase (u : GaussianIntˣ) :
    rotorAdd n α (phase u u) = ComplexDigits.slotPhase n (α ⊕ α) u :=
  AddEquiv.ext fun x => funext fun
    | .inl i => rotorAct_phase_inl u u x i
    | .inr i => rotorAct_phase_inr u u x i

theorem rotorAct_binary (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.binary n α α (rotorAct n α g x) =
      let y := ComplexDigits.binary n α α x
      (ComplexDigits.slotG _ _ (g.1 0 0) y.1 + ComplexDigits.slotG _ _ (g.1 0 1) y.2,
       ComplexDigits.slotG _ _ (g.1 1 0) y.1 + ComplexDigits.slotG _ _ (g.1 1 1) y.2) :=
  Prod.ext (funext (rotorAct_inl g x)) (funext (rotorAct_inr g x))

end Return
end OAI.NumberTheory.Transcendence.Schanuel
