module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs

/-!
# Lag — graphs of graded polarizations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

abbrev Sub (n : Type) := Submodule ℂ (n → ℂ)
abbrev Lag (n : Type) := Sub (n ⊕ n)

/-- Character on the `-w` Tate twist. -/
def charge (w : ℤ) (z : HT) : ℂˣ := (z.1 * z.2) ^ w

lemma charge_weil (w : ℤ) : charge w weilParam = 1 := by
  have : weilParam.1 * weilParam.2 = 1 := Units.ext (by simp [weilParam])
  rw [charge, this, _root_.one_zpow]

/-- Duplicated action. -/
def dup (g : GL n ℂ) (a : ℂˣ) : GL (n ⊕ n) ℂ :=
  glSum (g, a • glDual g)

lemma dup_mulVec (g : GL n ℂ) (a : ℂˣ) (x ξ : n → ℂ) :
    (dup g a).val *ᵥ Sum.elim x ξ =
      Sum.elim (g.val *ᵥ x) ((a • glDual g).val *ᵥ ξ) := by
  rw [dup, glSum_val, fromBlocks_mulVec_sumElim_diag]

variable (n) in
lemma dup_one : dup (1 : GL n ℂ) 1 = 1 := by
  rw [dup, map_one, one_smul, Prod.mk_one_one, map_one]

lemma dup_mul (g h : GL n ℂ) (a b : ℂˣ) :
    dup (g * h) (a * b) = dup g a * dup h b := by
  unfold dup
  rw [← map_mul, map_mul, Prod.mk_mul_mk, gl_smul_mul, gl_mul_smul, mul_smul]

lemma dup_inv (g : GL n ℂ) (a : ℂˣ) :
    dup g⁻¹ a⁻¹ = (dup g a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← dup_mul, inv_mul_cancel, inv_mul_cancel, dup_one])

/-! ### Projection -/

lemma peel {u v : Type} {R : Type*} (p : u ⊕ v → R) :
    ∃ x y, p = (x ⊕ᵥ y) :=
  ⟨p ∘ Sum.inl, p ∘ Sum.inr, funext (by rintro (_|_) <;> rfl)⟩

def front (n : Type) [DecidableEq n] : Matrix n (n ⊕ n) ℂ :=
  fromCols 1 0

lemma front_mulVec (x ξ : n → ℂ) :
    front n *ᵥ (x ⊕ᵥ ξ) = x := by
  rw [front, fromCols_mulVec_sumElim, one_mulVec, zero_mulVec, add_zero]

def view (L : Lag n) : Sub n :=
  L.map (front n).mulVecLin

lemma mem_view {x : n → ℂ} {L : Lag n} :
    x ∈ view L ↔ ∃ ξ, (x ⊕ᵥ ξ) ∈ L := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨x,ξ,rfl⟩ := peel p
    refine ⟨ξ, ?_⟩
    rwa [mulVecLin_apply, front_mulVec]
  · rintro ⟨ξ,hξ⟩
    exact ⟨_,hξ,front_mulVec ..⟩

lemma view_dup (L : Lag n) (g : GL n ℂ) (a : ℂˣ) :
    view (glSub (dup g a) L) = glSub g (view L) := by
  refine (msq_glSub_map ?_ L).symm
  unfold front dup
  rw [glSum_val, fromCols_mul_fromBlocks, mul_fromCols]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero]

lemma twist_front (σ : GalC) : twist σ (front n) = front n := by
  rw [front, twist_fromCols, twist_one, twist_zero]

lemma twistSub_view (σ : GalC) (L : Lag n) :
    twistSub σ (view L) = view (twistSub σ L) := by
  rw [view, twistSub_map, twist_front]
  rfl

variable {K : Type} [Field K] [Algebra K ℂ]

lemma view_defined {L : Lag n} (h : DefinedOver K (SetLike.coe L)) :
    DefinedOver K (SetLike.coe (view L)) :=
  h.mat_map (fun σ _ ↦ twist_front σ)

/-! ### Pushforward -/

def push (f : Matrix m n ℂ) (L : Lag n) : Lag m :=
  (L.comap (fromBlocks 1 0 0 fᵀ).mulVecLin).map
    (fromBlocks f 0 0 1).mulVecLin

variable {L : Lag n} {f : Matrix m n ℂ}

lemma mem_push {y η : m → ℂ} :
    (y ⊕ᵥ η) ∈ push f L ↔ ∃ x, (x ⊕ᵥ fᵀ *ᵥ η) ∈ L ∧ f *ᵥ x = y := by
  constructor
  · rintro ⟨p,hp,E⟩
    obtain ⟨x,ξ,rfl⟩ := peel p
    rw [SetLike.mem_coe, Submodule.mem_comap] at hp
    rw [mulVecLin_apply, fromBlocks_mulVec_sumElim_diag, one_mulVec] at hp E
    obtain rfl : ξ = η := funext fun i ↦ congrFun E (.inr i)
    exact ⟨x,hp,funext fun i ↦ congrFun E (.inl i)⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x ⊕ᵥ η, Submodule.mem_comap.mpr ?_, ?_⟩ <;>
      simp only [mulVecLin_apply, fromBlocks_mulVec_sumElim_diag, one_mulVec, hx]

lemma twistSub_push (σ : GalC) (f : Matrix m n ℂ) (L : Lag n) :
    twistSub σ (push f L) = push (twist σ f) (twistSub σ L) := by
  simp only [push, twistSub_map, twistSub_comap, ← fromRows_fromCols_eq_fromBlocks,
    twist_fromRows, twist_fromCols, twist_zero, twist_one, twist_matrix_transpose]

lemma push_defined (hL : DefinedOver K (SetLike.coe L)) (hf : IsRationalPoint K f) :
    DefinedOver K (SetLike.coe (push f L)) := by
  rw [definedOver_iff_twistSub]
  intro σ hs
  rw [twistSub_push, hL.twistSub_eq hs, hf σ hs]

lemma dup_push {g : GL n ℂ} {k : GL m ℂ} {f' : Matrix m n ℂ}
    (h : f' * g.val = k.val * f) (a : ℂˣ) (L : Lag n) :
    glSub (dup k a) (push f L) = push f' (glSub (dup g a) L) := by
  unfold push
  rw [msq_glSub_map (a := glSum (g, a • glDual k)) (f' := fromBlocks f' 0 0 1),
      msq_glSub_comap (b := dup g a) (f' := fromBlocks 1 0 0 f'ᵀ)]
  all_goals simp only [dup, glSum_val, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  · rw [gl_smul_val, gl_smul_val, Matrix.mul_smul, Matrix.smul_mul, msq_dual h]
  · rw [h]

lemma push_one (L : Lag n) : push 1 L = L := by
  ext p
  obtain ⟨x,ξ,rfl⟩ := peel p
  simp [mem_push]

lemma push_gl (g : GL n ℂ) (L : Lag n) :
    push g.val L = glSub (dup g 1) L := by
  have := dup_push (g := 1) (k := g) (f := 1) (f' := g.val)
    (by rw [Units.val_one]) 1 L
  rwa [push_one, dup_one, glSub_one, eq_comm] at this

/-! ## Colors

We package properties cleanly separated by what does / doesn't
vary in disk Betti frames.
-/

/-- Static polarizing conditions.
`V ≤ U` is the jump in weight w. -/
structure Ink (w : ℤ) (V U : Sub n) (L : Lag n) : Prop where
  defined : DefinedOver ℚ (SetLike.coe L)
  sym {x ξ y η} : (x ⊕ᵥ ξ) ∈ L → (y ⊕ᵥ η) ∈ L →
    ξ ⬝ᵥ y = (-1 : ℂ)^w * (η ⬝ᵥ x)
  bound {x ξ} : (x ⊕ᵥ ξ) ∈ L → x ∈ U
  back {x} : x ∈ V → (x ⊕ᵥ 0) ∈ L
  lift {ξ} : ξ ∈ dotPerp V → ∃ x, (x ⊕ᵥ ξ) ∈ L

/-- Polarizing conditions. -/
structure Paint (w : ℤ) (V U : Sub n) (T : HT → GL n ℂ) (L : Lag n)
    : Prop extends Ink w V U L where
  stable (z) : glSub (dup (T z) (charge w z)) L = L
  pos {x ξ} : (x ⊕ᵥ ξ) ∈ L → ξ ∉ dotPerp U →
    0 < (-1 : ℂ)^w * (star ξ ⬝ᵥ (T weilParam).val *ᵥ x)

variable {w : ℤ} {V U : Sub n} {Y X : Sub m} {T : HT → GL n ℂ} {S : HT → GL m ℂ}
variable {x ξ : n → ℂ}

namespace Ink

lemma send (h : Ink w V U L) (hf : IsRationalPoint ℚ f)
    (hv : V.map f.mulVecLin = Y) (hu : U.map f.mulVecLin = X) :
    Ink w Y X (push f L) where
  defined := push_defined h.defined hf
  sym h1 h2 := by
    obtain ⟨x,hx,rfl⟩ := mem_push.mp h1
    obtain ⟨y,hy,rfl⟩ := mem_push.mp h2
    rw [← transpose_mulVec_dotProduct, ← transpose_mulVec_dotProduct]
    exact h.sym hx hy
  bound h1 := by
    obtain ⟨x,hx,rfl⟩ := mem_push.mp h1
    rw [← hu]
    exact ⟨_, h.bound hx, rfl⟩
  back h1 := by
    rw [← hv] at h1
    obtain ⟨x,hx,rfl⟩ := h1
    exact mem_push.mpr ⟨x, by rw [mulVec_zero]; exact h.back hx, rfl⟩
  lift h1 := by
    rw [← hv, dotPerp_map, Submodule.mem_comap, mulVecLin_apply] at h1
    obtain ⟨x,hx⟩ := h.lift h1
    exact ⟨_, mem_push.mpr ⟨x,hx,rfl⟩⟩

section
omit [DecidableEq n]

lemma conj (h : Ink w V U L) (hx : (x ⊕ᵥ ξ) ∈ L) :
    (star x ⊕ᵥ star ξ) ∈ L := by
  let σ := Complex.conjAe.toRingEquiv
  have e : twist σ (x ⊕ᵥ ξ) = star x ⊕ᵥ star ξ := funext (by rintro (_|_) <;> rfl)
  rwa [← e, ← h.defined.twistSub_eq (Fixes.rat σ), twist_mem_twistSub]

lemma ann (h : Ink w V U L) (hx : (x ⊕ᵥ ξ) ∈ L) : ξ ∈ dotPerp V := by
  refine mem_dotPerp.mpr fun y hy ↦ ?_
  rw [h.sym hx (h.back hy), zero_dotProduct, mul_zero]

lemma radical (h : Ink w V U L) (hx : (x ⊕ᵥ ξ) ∈ L)
    (hξ : ξ ∈ dotPerp U) : x ∈ V := by
  rw [← dotPerp_dotPerp V, mem_dotPerp]
  intro η hy
  obtain ⟨y,hy⟩ := h.lift hy
  rw [dotProduct_comm, h.sym hy hx, mem_dotPerp.mp hξ _ (h.bound hy), mul_zero]

lemma le (h : Ink w V U L) : V ≤ U :=
  fun _ hx ↦ h.bound (h.back hx)

lemma radical_left (h : Ink w V U L) : (x ⊕ᵥ 0) ∈ L ↔ x ∈ V :=
  ⟨fun hx ↦ h.radical hx (Submodule.zero_mem _), h.back⟩

end

lemma radical_iff (h : Ink w V U L) (full : view L = U) (hx : (x ⊕ᵥ ξ) ∈ L) :
    ξ ∈ dotPerp U ↔ x ∈ V := by
  refine ⟨h.radical hx, fun hxv ↦ mem_dotPerp.mpr fun y hy ↦ ?_⟩
  rw [← full, mem_view] at hy
  obtain ⟨η,hy⟩ := hy
  rw [h.sym hx hy, mem_dotPerp.mp (h.ann hy) _ hxv, mul_zero]

end Ink

namespace Paint

lemma send (h : Paint w V U T L) (hf : IsRationalPoint ℚ f)
    (hv : V.map f.mulVecLin = Y) (hu : U.map f.mulVecLin = X)
    (comm : ∀ z, f * (T z).val = (S z).val * f) :
    Paint w Y X S (push f L) where
  toInk := h.toInk.send hf hv hu
  stable z := by rw [dup_push (comm z), h.stable]
  pos {y η} h1 h2 := by
    obtain ⟨x,hx,rfl⟩ := mem_push.mp h1
    rw [← hu, dotPerp_map, Submodule.mem_comap, mulVecLin_apply] at h2
    have key : star (fᵀ *ᵥ η) = fᵀ *ᵥ star η := by
      have e := twist_matrix_mulVec Complex.conjAe.toRingEquiv fᵀ η
      rw [hf.transpose _ (Fixes.rat _)] at e
      exact e
    rw [mulVec_mulVec, ← comm, ← mulVec_mulVec, ← transpose_mulVec_dotProduct, ← key]
    exact h.pos hx h2

lemma act (h : Paint w V U T L) (z : HT) (hx : (x ⊕ᵥ ξ) ∈ L) :
    ((T z).val *ᵥ x ⊕ᵥ (charge w z • glDual (T z)).val *ᵥ ξ) ∈ L := by
  rwa [← dup_mulVec, ← h.stable z, gl_mem_glSub]

lemma full (h : Paint w V U T L) : view L = U := by
  apply le_antisymm
  · rintro x hx
    obtain ⟨ξ,hx⟩ := mem_view.mp hx
    exact h.bound hx
  rw [← dotPerp_dotPerp (view L), le_dotPerp]
  intro ξ hξ
  have hv : V ≤ view L := fun x hx ↦ mem_view.mpr ⟨0, h.back hx⟩
  obtain ⟨x,hx⟩ := h.lift (dotPerp_anti hv hξ)
  have starh := h.toInk.conj (h.act weilParam hx)
  by_contra no
  have hpos := h.pos hx no
  have e := congrArg star (mem_dotPerp.mp hξ _ (mem_view.mpr ⟨_, starh⟩))
  rw [← star_dotProduct_star, star_star, star_zero, dotProduct_comm] at e
  rw [e, mul_zero] at hpos
  exact lt_irrefl _ hpos

lemma rad (h : Paint w V U T L) (hx : (x ⊕ᵥ ξ) ∈ L) :
    ξ ∈ dotPerp U ↔ x ∈ V :=
  h.toInk.radical_iff h.full hx

end Paint

/-! ### Polarization by matrices -/

/-- Polarization properties of an ambient bilinear form `B`.
Its restriction to `U` descends to `U/V` and is a polarization
(q-rationality stated separately). -/
structure Form (w : ℤ) (V U : Sub n) (T : HT → GL n ℂ) (B : Matrix n n ℂ)
    : Prop where
  sym (x : n → ℂ) (_ : x ∈ U) (y : n → ℂ) (_ : y ∈ U) :
    x ⬝ᵥ B *ᵥ y = (-1 : ℂ)^w * (y ⬝ᵥ B *ᵥ x)
  radical (x : n → ℂ) (_ : x ∈ U) :
    (∀ y ∈ U, y ⬝ᵥ B *ᵥ x = 0) ↔ x ∈ V
  hodge (z : HT) (x : n → ℂ) (_ : x ∈ U) (y : n → ℂ) (_ : y ∈ U) :
    (T z).val *ᵥ x ⬝ᵥ B *ᵥ ((T z).val *ᵥ y) =
      (z.1.val * z.2.val)^w * (x ⬝ᵥ B *ᵥ y)
  pos (x : n → ℂ) (_ : x ∈ U) (_ : x ∉ V) :
    0 < star x ⬝ᵥ B *ᵥ ((T weilParam).val *ᵥ x)

/-- Section of the graph over its projection. -/
def Shows (L : Lag n) (B : Matrix n n ℂ) : Prop :=
  ∀ ⦃x⦄, x ∈ view L → (x ⊕ᵥ B *ᵥ x) ∈ L

variable {B : Matrix n n ℂ} {y η : n → ℂ}

namespace Paint

lemma show_mem (h : Paint w V U T L) (b : Shows L B) (hx : x ∈ U) :
    (x ⊕ᵥ B *ᵥ x) ∈ L :=
  b (h.full.symm ▸ hx)

lemma value (h : Paint w V U T L) (b : Shows L B)
    (hx : x ∈ U) (hy : (y ⊕ᵥ η) ∈ L) :
    x ⬝ᵥ B *ᵥ y = x ⬝ᵥ η := by
  rw [dotProduct_comm, h.sym (h.show_mem b (h.bound hy)) (h.show_mem b hx),
      ← h.sym hy (h.show_mem b hx), dotProduct_comm]

lemma form (h : Paint w V U T L) (b : Shows L B) : Form w V U T B where
  sym x hx y hy := by
    rw [dotProduct_comm, h.sym (h.show_mem b hy) (h.show_mem b hx), dotProduct_comm]
  radical x hx := by
    rw [← h.rad (h.show_mem b hx), mem_dotPerp]
    simp only [dotProduct_comm (B *ᵥ x)]
  hodge z x hx y hy := by
    rw [h.value b (h.bound (h.act z (h.show_mem b hx))) (h.act z (h.show_mem b hy)),
      gl_smul_val, smul_mulVec, dotProduct_smul, glDual_val, dotProduct_comm,
      transpose_mulVec_dotProduct, mulVec_mulVec, Units.inv_mul, one_mulVec,
      charge, Units.val_zpow_eq_zpow_val, Units.val_mul, dotProduct_comm, smul_eq_mul]
  pos x hx hxv := by
    have g := h.show_mem b hx
    rw [dotProduct_comm, h.sym (h.show_mem b (h.bound (h.act weilParam g))) (h.toInk.conj g)]
    exact h.pos g (mt (h.rad g).mp hxv)

/-- If a relation on de Rham side has a section, this
is how the form compares to Betti. -/
lemma compare (h : Paint w V U T L) (b : Shows L B)
    (p : GL n ℂ) (a : ℂˣ) (D : Matrix n n ℂ)
    (hd : Shows (glSub (dup p a) L) D) (hx : x ∈ U) (hy : y ∈ U) :
    p.val *ᵥ x ⬝ᵥ D *ᵥ (p.val *ᵥ y) = a.val * (x ⬝ᵥ B *ᵥ y) := by
  have key := hd (x := p.val *ᵥ y) (by rwa [view_dup, gl_mem_glSub, h.full])
  rw [mem_glSub, ← dup_inv, dup_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec] at key
  rw [h.value b hx key, gl_smul_val, smul_mulVec, dotProduct_smul, smul_eq_mul, Units.mul_inv_cancel_left,
    glDual_val, inv_inv, dotProduct_comm x, transpose_mulVec_dotProduct, dotProduct_comm]

end Paint

def rear (n : Type) [DecidableEq n] : Matrix n (n ⊕ n) ℂ :=
  fromCols 0 1

lemma rear_mulVec (x ξ : n → ℂ) :
    rear n *ᵥ (x ⊕ᵥ ξ) = ξ := by
  rw [rear, fromCols_mulVec_sumElim, one_mulVec, zero_mulVec, zero_add]

lemma shows_rear (S : Matrix (n ⊕ n) n ℂ)
    (h : ∀ x ∈ view L, S *ᵥ x ∈ L ∧ front n *ᵥ (S *ᵥ x) = x) :
    Shows L (rear n * S) := by
  intro x hx
  obtain ⟨z,η,E⟩ := peel (S *ᵥ x)
  have e := h x hx
  rw [E, front_mulVec] at e
  rw [← mulVec_mulVec, E, rear_mulVec, ← e.2]
  exact e.1

lemma exists_shows (h : DefinedOver ℚ (SetLike.coe L)) :
    ∃ B : Matrix n n ℚ, Shows L (B.map (algebraMap ℚ ℂ)) := by
  obtain ⟨P,hP,_,rP⟩ := h.exists_minj_range (Fintype.card_fin _).symm
  obtain ⟨A,hA,iA,rA⟩ := (view_defined h).exists_minj_range (Fintype.card_fin _).symm
  obtain ⟨F,hF,eF⟩ := hA.exists_leftInverse iA
  have rel (u) : F *ᵥ (A *ᵥ u) = u := by rw [mulVec_mulVec, eF, one_mulVec]

  have ret (x) (hx : x ∈ view L) : A *ᵥ (F *ᵥ x) = x := by
    obtain ⟨y,rfl⟩ := rA.ge hx
    rw [mulVecLin_apply, rel]
  have sur : Function.Surjective (F * front n * P).mulVec := by
    intro y
    obtain ⟨p,hp,eq⟩ := rA.le (show A *ᵥ y ∈ A.mulVecLin.range from ⟨_, rfl⟩)
    obtain ⟨q,rfl⟩ := rP.ge hp
    rw [mulVecLin_apply, mulVecLin_apply] at eq
    exact ⟨q, by rw [← mulVec_mulVec, ← mulVec_mulVec, eq, rel]⟩
  obtain ⟨G,hG,eG⟩ := ((hF.mat_mul (fun σ _ ↦ twist_front σ)).mat_mul hP).exists_rightInverse sur
  have hr : IsRationalPoint ℚ (rear n) := by
    intro σ _
    rw [rear, twist_fromCols, twist_zero, twist_one]
  obtain ⟨D,eD⟩ := isRationalPoint_matrix_iff_range.mp (hr.mat_mul (hP.mat_mul (hG.mat_mul hF)))
  refine ⟨D, eD.symm ▸ shows_rear _ ?_⟩
  intro x hx
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have mem : P *ᵥ (G *ᵥ (F *ᵥ x)) ∈ L := rP.le ⟨_, rfl⟩
  refine ⟨mem, ?_⟩
  rw [← ret (front n *ᵥ _) ⟨_, mem, rfl⟩, mulVec_mulVec (M := F),
    mulVec_mulVec (M := (F * front n)), mulVec_mulVec (M := F * front n * P),
    eG, one_mulVec, ret x hx]

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
