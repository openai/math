module

public import OAI.NumberTheory.Langlands.NFlag.ArrayDisp
public import OAI.NumberTheory.Langlands.SignExtraction
public import OAI.NumberTheory.Langlands.AbelWalsh

/-!
# Binary exchange via shears
-/

@[expose] public section

noncomputable section

open OAI.InformationTheory.Langlands

namespace OAI.NumberTheory.Langlands.Law.Shear

open Walsh MatIso

variable {I κ R : Type*}
  (e : I ≃ (κ → Bool) × R)

def addr (x : I) : κ → Bool := (e x).1

def addAt (y : κ → Bool) : Equiv.Perm I :=
  e.trans (((Walsh.shift y).prodCongr (Equiv.refl _)).trans e.symm)

theorem e_addAt (x : I) (y : κ → Bool) :
    e (addAt e y x) = (Walsh.xor y (e x).1, (e x).2) := by
  simp [addAt]
  rfl

def forward : Equiv.Perm (I × I) where
  toFun p := (p.1, addAt e (addr e p.1) p.2)
  invFun p := (p.1, (addAt e (addr e p.1)).symm p.2)
  left_inv _ := Prod.ext rfl (Equiv.symm_apply_apply ..)
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply ..)

def reverse : Equiv.Perm (I × I) :=
  (Equiv.prodComm _ _).trans ((forward e).trans (Equiv.prodComm _ _))

/-- Two reverse shears, one forward (so only one change on the active side). -/
def exchange : Equiv.Perm (I × I) :=
  (reverse e).trans ((forward e).trans (reverse e))

private theorem xor_cancel (x y : κ → Bool) :
    Walsh.xor x (Walsh.xor y x) = y := by
  funext i
  simp [Walsh.xor, Bool.xor_comm]

private theorem xor_cancel' (x y : κ → Bool) :
    Walsh.xor (Walsh.xor x y) x = y := by
  rw [Walsh.xor_comm x y, Walsh.xor_comm, xor_cancel]

theorem exchange_apply (x z : I) :
    e (exchange e (x,z)).1 = ((e z).1, (e x).2) ∧
    e (exchange e (x,z)).2 = ((e x).1, (e z).2) := by
  let x' := addAt e (addr e z) x
  let z' := addAt e (addr e x') z
  change e (addAt e (addr e z') x') = _ ∧ e z' = _
  simp [addr, z', x', e_addAt, xor_cancel', xor_cancel]

variable [Finite I] [Finite κ] [Finite R]

def had : MatIso I I :=
  ((MatIso.walsh κ).kronecker (.refl R)).pull e e

theorem had_addAt (u x : I) (y : κ → Bool) :
    (had e).mat u (addAt e y x) = (had e).mat u x * chi y (addr e u) := by
  simp [had, addr, e_addAt, chi_xor]
  rw [chi_comm _ y]
  ring

def ctrl : MatIso (I × I) (I × I) :=
  blocksProd fun x => character (addr e) (addr e x)

omit [Finite R] in
theorem ctrl_diag [DecidableEq I] :
    (ctrl e).mat = Matrix.diagonal (fun p => chi (addr e p.1) (addr e p.2)) := by
  ext ⟨x,z⟩ ⟨x',z'⟩
  simp [ctrl, mat_blocksProd_apply, mat_character, Matrix.diagonal_apply, ite_and]

theorem forward_conj :
    (ofEquiv (forward e)).trans ((MatIso.refl I).kronecker (had e)) =
      ((MatIso.refl I).kronecker (had e)).trans (ctrl e) := by
  classical
  let := Fintype.ofFinite I
  apply MatIso.ext
  rw [mat_ofEquiv_trans, mat_trans, ctrl_diag]
  ext ⟨u,v⟩ ⟨x,z⟩
  simp [forward, had_addAt, mat_refl, Matrix.one_apply]
  split
  · subst x
    ring
  · simp

theorem reverse_conj :
    (ofEquiv (reverse e)).trans ((had e).kronecker (.refl I)) =
      ((had e).kronecker (.refl I)).trans (ctrl e) := by
  classical
  let := Fintype.ofFinite I
  apply MatIso.ext
  rw [mat_ofEquiv_trans, mat_trans, ctrl_diag]
  ext ⟨u,v⟩ ⟨x,z⟩
  simp [reverse, forward, had_addAt, mat_refl, Matrix.one_apply]
  split
  · subst z
    rw [chi_comm]
    ring
  · simp

variable [Nonempty I]
  {C : Ac} [Abel C] [Measured C] [QLinear C] {n : ℕ} {P : C}

theorem exchange_le (F : NFlag n (Sb (copies I P))) {r : ℝ}
    (hs : ∀ y, F.motion (character (addr e) y) ≤ r) :
    (F.replicate I).motion (ofEquiv (exchange e)) ≤ 3*r + 2*F.motion (had e) := by
  let G := F.replicate I
  have hr := (F.motion_nonneg _).trans (hs (fun _ => false))
  have hc : G.motion (ctrl e) ≤ r :=
    F.motion_blocks_le (fun x => character (addr e) (addr e x)) hr (fun _ => hs _)
  let v := ofEquiv (reverse e)
  let w := ofEquiv (forward e)
  have hv : G.motion v ≤ r := by
    refine (G.motion_conj' _ _ _ (reverse_conj e)).trans ?_
    simpa only [G, NFlag.motion_kronecker, NFlag.motion_refl, mul_zero, add_zero] using
      (show _ ≤ r from hc)
  have hw : G.motion w ≤ r + 2*F.motion (had e) := by
    refine (G.motion_conj' _ _ _ (forward_conj e)).trans ?_
    unfold G
    rw [NFlag.motion_kronecker]
    exact add_le_add hc le_rfl
  rw [exchange, ofEquiv_trans, ofEquiv_trans]
  refine (G.motion_trans v (w.trans v)).trans ?_
  linarith only [hv, hw, G.motion_trans w v]

end OAI.NumberTheory.Langlands.Law.Shear

namespace OAI.NumberTheory.Langlands.Law.Shear

variable {ι α κ : Type*}
  (e : α ≃ (κ → Bool)) (i : ι)

def slot : (ι → α) ≃ (κ → Bool) × ({j // j ≠ i} → α) := by
  classical
  exact (Equiv.piSplitAt i (fun _ => α)).trans (e.prodCongr (.refl _))

theorem addr_slot : addr (slot e i) = fun x => e (x i) := rfl

theorem exchange_slot : exchange (slot e i) = Word.flip α {i} := by
  classical
  refine Equiv.ext ?_
  rintro ⟨x,z⟩
  obtain ⟨hx,hz⟩ := exchange_apply (slot e i) x z
  apply Prod.ext <;> apply (slot e i).injective
  · rw [hx]
    refine Prod.ext (show e (z i) = e ((Word.flip α {i} (x,z)).1 i) by simp [Word.flip_fst]) ?_
    exact funext fun j => show x j = _ from (by simp [slot, Word.flip_fst, j.property])
  · rw [hz]
    refine Prod.ext (show e (x i) = e ((Word.flip α {i} (x,z)).2 i) by simp [Word.flip_snd]) ?_
    exact funext fun j => show z j = _ from (by simp [slot, Word.flip_snd, j.property])

end OAI.NumberTheory.Langlands.Law.Shear

namespace OAI.NumberTheory.Langlands.MatIso

def request {I : Type*} [Finite I] (u : MatIso I I) : KraftBook (Matrix I I ℚ) :=
  .pair (.one u.mat) (.one u.symm.mat)

theorem request_motion {I : Type*} [Finite I] (u : MatIso I I)
    {C : Ac} [Abel C] [Measured C] [QLinear C] {n : ℕ} {P : C}
    (F : NFlag n (Sb (copies I P))) {f : ℕ → ℕ}
    (h : u.request.All (fun M k => F.MatLoss M (f k))) :
    F.motion u ≤ f 1 := by
  unfold request at h
  exact F.motion_le u _ h.left.one h.right.one

end OAI.NumberTheory.Langlands.MatIso

namespace OAI.NumberTheory.Langlands.Law.Blocks

open Real MatIso Shear

variable {ι α κ : Type*} [Fintype ι] [Finite α] [Finite κ]
  {n : ℕ} (d : Blocks ι n) (e : α ≃ (κ → Bool))

def book : KraftBook (Matrix (ι → α) (ι → α) ℚ) :=
  .pair (had (slot e d.start)).request
    (.unary fun j : Fin n => (ofEquiv (Word.perm α (d.step j))).request)

variable {C : Ac} [Abel C] [Measured C] [QLinear C] {m : ℕ} {P : C}

theorem switch_le (F : NFlag m (Sb (copies (ι → α) P))) {D : ℕ}
    (h : (d.book e).All (fun M k => F.MatLoss M (D * (k + 1)))) {r : ℝ}
    (hs : ∀ y, F.motion (character (fun x => e (x d.start)) y) ≤ r) :
    F.switchRms ≤ √(2^n) * (3*r + 134*D) := by
  unfold book at h
  have : Nonempty α := ⟨e.symm (fun _ => false)⟩
  have sw := F.switchRms_blocks d (r := 4 * D) (by positivity) (fun j hj => by
    refine (request_motion _ F (f := fun k => D * (1 + (j+1+k) + 1))
      (h.right.unary ⟨j,hj⟩)).trans ?_
    push_cast
    linarith only [show (0:ℝ) ≤ D * (j:ℝ) by positivity])
  rw [← exchange_slot e] at sw
  refine sw.trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  have hf := exchange_le (slot e d.start) F hs
  have hh := request_motion _ F (f := fun k => D * (1 + k + 1)) h.left
  push_cast at hh
  linarith only [hf, hh]

def bit : Bool ≃ (Unit → Bool) where
  toFun b _ := b
  invFun f := f ()
  left_inv _ := rfl
  right_inv _ := funext fun _ => rfl

def bitBook : KraftBook (Matrix (ι → Bool) (ι → Bool) ℚ) :=
  .pair (d.book bit) (.table 1 (ι := Unit → Bool) (by simp)
    (fun y => (character (fun x => bit (x d.start)) y).request))

theorem switch_bit_le (F : NFlag m (Sb (copies (ι → Bool) P))) {D : ℕ}
    (h : d.bitBook.All (fun M k => F.MatLoss M (D * (k + 1)))) :
    F.switchRms ≤ √(2^n) * (280 * D) := by
  unfold bitBook at h
  convert switch_le d bit F (D := D * 2) ?_ (r := (D:ℝ) * 4) ?_ using 1
  · push_cast; ring
  · intro i
    exact NFlag.Loss.mono (h.left i) (by rw [mul_assoc]; gcongr; omega)
  · intro y
    convert (request_motion _ F (f := fun k => D * (1 + (1 + k) + 1))
      (h.right.table y)) using 1
    push_cast; ring

end OAI.NumberTheory.Langlands.Law.Blocks
