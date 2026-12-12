module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Drive
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor

/-!
# Composing drives: fusion and amplification

Algebra common to direct sums and tensor products. Two main features:
1. Restricting a `View` to either binary-operation input.
2. Amplifying gates by a spectator sheet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Matrix Groups MatrixApprox Filter
open scoped Kronecker


variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime] {ℓ : Nat.Primes}

variable {J₁ J₂ J Y : Type}
variable [DecidableEq J₁] [Fintype J₁] [DecidableEq J₂] [Fintype J₂]
variable [DecidableEq J] [Fintype J] [DecidableEq Y] [Fintype Y]

variable {R₁ : Pair K p J₁} {R₂ : Pair K p J₂} {R : Pair K p J}


/-- Binary matrix operation inducing `R` from `R₁, R₂`. -/
structure Fusion (R₁ : Pair K p J₁) (R₂ : Pair K p J₂) (R : Pair K p J) where
  op {A : Type} [CommRing A] (m : Matrix J₁ J₁ A) (n : Matrix J₂ J₂ A) : Matrix J J A
  op_one (A : Type) [CommRing A] : op (A := A) 1 1 = 1
  op_mul {A : Type} [CommRing A] (m m' : Matrix J₁ J₁ A) (n n' : Matrix J₂ J₂ A) :
    op (m * m') (n * n') = op m n * op m' n'
  natural {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (m : Matrix J₁ J₁ A) (n : Matrix J₂ J₂ A) :
    (op m n).map f = op (m.map f) (n.map f)
  entries₁ {A : Type} [CommRing A] (m : Matrix J₁ J₁ A) (i j : J) :
    op m 1 i j = 0 ∨ op m 1 i j = 1 ∨ ∃ a b, op m 1 i j = m a b
  entries₂ {A : Type} [CommRing A] (m : Matrix J₂ J₂ A) (i j : J) :
    op 1 m i j = 0 ∨ op 1 m i j = 1 ∨ ∃ a b, op 1 m i j = m a b
  op_left : op R₁.left.P.val R₂.left.P.val = R.left.P.val
  op_right : op R₁.right.P.val R₂.right.P.val = R.right.P.val
  op_tr : op R₁.tr.val R₂.tr.val = R.tr.val
  op_pass (ℓ δ σ) : op (R₁.pass ℓ δ σ).val (R₂.pass ℓ δ σ).val = (R.pass ℓ δ σ).val

namespace Fusion

variable (φ : Fusion R₁ R₂ R)
variable {A B : Type} [CommRing A] [CommRing B]

def flip : Fusion R₂ R₁ R where
  op m n := φ.op n m
  op_one := φ.op_one
  op_mul m m' n n' := φ.op_mul n n' m m'
  natural f m n := φ.natural f n m
  entries₁ := φ.entries₂
  entries₂ := φ.entries₁
  op_left := φ.op_left
  op_right := φ.op_right
  op_tr := φ.op_tr
  op_pass := φ.op_pass

def gl (m : GL J₁ A) (n : GL J₂ A) : GL J A where
  val := φ.op m.val n.val
  inv := φ.op (m⁻¹).val (n⁻¹).val
  val_inv := by rw [← φ.op_mul, m.mul_inv, n.mul_inv, φ.op_one]
  inv_val := by rw [← φ.op_mul, m.inv_mul, n.inv_mul, φ.op_one]

lemma gl_one : φ.gl (A := A) 1 1 = 1 :=
  Units.ext (φ.op_one A)

lemma gl_mul (m m' : GL J₁ A) (n n' : GL J₂ A) :
    φ.gl (m * m') (n * n') = φ.gl m n * φ.gl m' n' :=
  Units.ext (φ.op_mul _ _ _ _)

lemma gl_inv (m : GL J₁ A) (n : GL J₂ A) :
    φ.gl (m⁻¹) (n⁻¹) = (φ.gl m n)⁻¹ := rfl

lemma gl_map (f : A →+* B) (m : GL J₁ A) (n : GL J₂ A) :
    GeneralLinearGroup.map f (φ.gl m n) =
      φ.gl (GeneralLinearGroup.map f m) (GeneralLinearGroup.map f n) :=
  Units.ext (φ.natural f _ _)

lemma igl_gl (m : GL J₁ ℤ) (n : GL J₂ ℤ) :
    igl A (φ.gl m n) = φ.gl (igl A m) (igl A n) :=
  φ.gl_map _ _ _

lemma gl_left : φ.gl R₁.left.P R₂.left.P = R.left.P :=
  Units.ext φ.op_left

lemma gl_right : φ.gl R₁.right.P R₂.right.P = R.right.P :=
  Units.ext φ.op_right

lemma gl_passMod (ℓ k δ σ) :
    φ.gl (R₁.passMod ℓ k δ σ) (R₂.passMod ℓ k δ σ) = R.passMod ℓ k δ σ := by
  rw [Pair.passMod, Pair.passMod, Pair.passMod, ← φ.gl_map]
  exact congrArg _ (Units.ext (φ.op_pass ..))

lemma dress_gl (P₁ : GL J₁ ℂ) (P₂ : GL J₂ ℂ) (m : GL J₁ ℤ) (n : GL J₂ ℤ) :
    dress (φ.gl P₁ P₂) (φ.gl m n) =
      φ.gl (dress P₁ m) (dress P₂ n) := by
  change _ * igl ℂ (φ.gl m n) * _ = _
  rw [φ.igl_gl, ← φ.gl_inv, ← φ.gl_mul, ← φ.gl_mul]
  rfl

/-- Request for first input. Second is `φ.flip.pull v`. -/
def pull (v : View R Y) : View R₁ Y where
  promote := {
    toFun := fun m => v.promote (φ.op m 1)
    map_one' := by simp [φ.op_one]
    map_mul' := by intros; rw [← map_mul, ← φ.op_mul, one_mul]
  }
  natural f m := by simp [v.natural, φ.natural]
  entries m i j := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rcases v.entries (φ.op m 1) i j with h | h | ⟨k, l, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rw [h]
      exact φ.entries₁ m k l
  D := v.D
  intertwine f _ _ h := by
    apply v.intertwine f
    rw [← φ.op_tr, φ.natural, ← φ.op_mul, ← φ.op_mul, one_mul, mul_one, h]

lemma rep_pull (v : View R Y) (d : ℕ) (P₁ : GL J₁ ℂ) (P₂ : GL J₂ ℂ) (m : GL J₁ ℤ) :
    (φ.pull v).rep d (dress P₁ m).val =
      v.rep d (dress (φ.gl P₁ P₂) (φ.gl m 1)).val := by
  rw [dress_gl, map_one]
  rfl

end Fusion

/-! ## Spectator sheets -/

namespace Amplify

variable {H G T M A B : Type}
variable [Fintype H] [Fintype G] [Fintype T] [Fintype M]
variable [DecidableEq T]

-- G is joint sheet space, H is active, T is spectator.
variable (e : G ≃ H × T)

def idx (e : G ≃ H × T) : G × M ≃ T × (H × M) :=
  ((e.trans (Equiv.prodComm ..)).prodCongr (.refl _)).trans (Equiv.prodAssoc ..)

/-- Duplicate a gate over spectator sheets. -/
def gate [CommRing A] (m : Matrix (H × M) (H × M) A) : Matrix (G × M) (G × M) A :=
  ((1 : Matrix T T A) ⊗ₖ m).submatrix (idx e) (idx e)

omit [Fintype H] [Fintype G] [Fintype T] [Fintype M] in
lemma gate_apply [CommRing A] (m : Matrix (H × M) (H × M) A)
    (x y : G) (i j : M) :
    gate e m (x, i) (y, j) =
      if (e x).2 = (e y).2 then m ((e x).1, i) ((e y).1, j) else 0 := by
  simp [gate, idx, kroneckerMap_apply, Matrix.one_apply]

lemma gate_mul [CommRing A] (m n : Matrix (H × M) (H × M) A) :
    gate e (m * n) = gate e m * gate e n := by
  unfold gate
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]

omit [Fintype H] [Fintype G] [Fintype T] [Fintype M] in
lemma map_gate [CommRing A] [CommRing B] {f : Type*} [FunLike f A B] [ZeroHomClass f A B]
    (σ : f) (m : Matrix (H × M) (H × M) A) :
    (gate e m).map σ = gate e (m.map σ) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp [gate_apply, apply_ite σ]

lemma near [NormedField A] {ε b : ℝ} {m n : Matrix (H × M) (H × M) A}
    (h : Near (ε * Fintype.card (H × M)) b m n) :
    Near (ε * Fintype.card (G × M)) b (gate e m) (gate e n) := by
  have h' := h.kronecker_left (MatSmall.one (m := T))
  rw [zero_add] at h'
  rw [Fintype.card_congr (idx e), Fintype.card_prod, Nat.cast_mul, mul_left_comm]
  exact h'.submatrix _ _

open Arith in
omit [Fintype G] [Fintype T] in
lemma height (m : Matrix (H × M) (H × M) qbar) :
    affineHeight (Function.uncurry (gate e m)) ≤ affineHeight (Function.uncurry m) := by
  have h := affineHeight_sumElim_le (Set.finite_range (Function.uncurry m))
    (Set.finite_range (0 : Unit → qbar))
  rw [affineHeight_zero, add_zero] at h
  refine le_trans (affineHeight_mono (Set.finite_range _) ?_) h
  rintro _ ⟨⟨⟨x,i⟩,⟨y,j⟩⟩,rfl⟩
  erw [Function.uncurry_apply_pair, gate_apply]
  split
  · exact ⟨.inl (((e x).1, i), ((e y).1, j)), rfl⟩
  · exact ⟨.inr (), rfl⟩

omit [Fintype T] in
lemma gate_copies [CommRing A] [DecidableEq M] [DecidableEq H] [DecidableEq G]
    (m : GL M A) :
    gate e (glCopies H m).val = (glCopies G m).val := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [gate_apply, glCopies_val_apply]
  by_cases h : x = y
  · simp [h]
  rw [ite_eq_right h]
  split
  · rename_i h'
    rw [ite_eq_right (fun h'' => h (e.injective (Prod.ext h'' h')))]
  · rfl

end Amplify

/-! ## Embedding either side of a panel -/

namespace Fusion

variable {S : Scale ℓ} {H T G cmd cmd' : Type}
variable [DecidableEq H] [DecidableEq T] [DecidableEq G]
variable [Fintype H] [Fintype T] [Fintype G]
variable (φ : Fusion R₁ R₂ R) (e : G ≃ H × T) (v : View R Y)

open Amplify

omit [Fintype H] [Fintype T] [Fintype G] in
/-- If the fused command i' is just command i and idle, its ideal gate is the
amplification. -/
lemma gate_ideal (D : Panel J₁ S H cmd) (D' : Panel J S G cmd')
    (i : cmd) (i' : cmd') (hg : D'.g i' = φ.gl (D.g i) 1)
    (hm : ∀ x, e (D'.move i' x) = (D.move i (e x).1, (e x).2)) :
    gate e (D.ideal (φ.pull v) i) = D'.ideal v i' := by
  ext ⟨x,n⟩ ⟨y,m⟩
  rw [gate_apply]
  have he : x = D'.move i' y ↔
      (e x).1 = D.move i (e y).1 ∧ (e x).2 = (e y).2 := by
    rw [← e.injective.eq_iff, hm]
    exact Prod.ext_iff
  simp only [Panel.ideal, of_apply, he, hg, ← φ.gl_left]
  rw [← φ.rep_pull]
  by_cases h : (e x).2 = (e y).2 <;> simp [h]

lemma gate_bridge {ρ : qbar →+* ℂ_[p]} {ε : ℝ} {δ : GK K}
    {A A' : Gates S H Y cmd}
    (h : BridgeOK ρ (φ.pull v) ε δ A A') :
    BridgeOK ρ v ε δ (gate e ∘ A) (gate e ∘ A') where
  height i := (height e _).trans (h.height i)
  near i := by
    rw [Function.comp_apply, Function.comp_apply, map_gate, map_gate,
      ← gate_copies e, ← gate_copies e, ← gate_mul, ← gate_mul]
    exact Amplify.near e (h.near i)

omit [DecidableEq H] [DecidableEq G] [Fintype H] [Fintype T] [Fintype G] in
/-- Localization amplifies since nonzero blocks must preserve the spectator,
so the second factor contributes no relative motion. -/
lemma gate_localizes (D : Panel J₁ S H cmd) (D' : Panel J S G cmd')
    (fr : T → GL J₂ (ZMod S.N))
    (hf : ∀ x, D'.frame x = φ.gl (D.frame (e x).1) (fr (e x).2))
    (δ σ : GK K) {u : H → GL J₁ ℤ} (w : T → GL J₂ ℤ)
    {Z : Matrix (S.State H Y) (S.State H Y) ℂ}
    (hz : D.Localizes (φ.pull v) u (R₁.passMod ℓ S.level δ σ) Z) :
    D'.Localizes v (fun x => φ.gl (u (e x).1) (w (e x).2))
      (R.passMod ℓ S.level δ σ) (gate e Z) := by
  intro x y
  by_cases ht : (e x).2 = (e y).2
  · obtain ⟨z, h, h'⟩ := hz (e x).1 (e y).1
    refine ⟨z, fun hn => ?_, fun n m => ?_⟩
    · rw [Panel.center, Panel.center, hf, hf, ht, ← φ.gl_passMod]
      simp only [φ.igl_gl, ← φ.gl_inv, ← φ.gl_mul]
      exact congrArg₂ φ.gl (h hn) rfl
    · dsimp only
      rw [gate_apply, ite_eq_left ht, ht, ← φ.gl_inv, ← φ.gl_mul, mul_inv_cancel,
        ← φ.gl_right, ← φ.rep_pull]
      exact h' n m
  · exact ⟨0, by simp, by simp [gate_apply, ht]⟩

end Fusion

end OAI.NumberTheory.Transcendence.Exponential.Transport
