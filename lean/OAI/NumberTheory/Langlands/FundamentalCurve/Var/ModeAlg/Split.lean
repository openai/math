module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Compression

/-!
# Matrices split over colours
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

variable {C : Type} (i : ι → C) (k : κ → C) (t : τ → C)

/-- Block diagonal according to the colour maps. -/
def Split (F : M.Rect ι κ) : Prop := ∀ a b, i a ≠ k b → F a b = 0

def pinch (F : M.Rect ι κ) : M.Rect ι κ :=
  open Classical in of fun a b => if i a = k b then F a b else 0

/-- Restrict to one colour. -/
def piece (F : M.Rect ι κ) (c : C) : M.Rect {a // i a = c} {b // k b = c} :=
  F.submatrix Subtype.val Subtype.val

lemma split_zero : M.Split i k 0 := fun _ _ _ => rfl

lemma split_eye : M.Split i i (M.eye _) := by
  classical
  intro a b hab
  simp [eye_apply, ne_of_apply_ne i hab]

lemma split_floor (p) : M.Split i i (M.floor p) := by
  intro a b hab
  simp [floor, M.split_eye i a b hab]

lemma split_entry (e : κ → ι) : M.Split i (i ∘ e) (M.entry e) := by
  classical
  intro a b hab
  simp [ne_of_apply_ne i hab]

lemma pinch_apply [DecidableEq C] (F) (a b) :
    M.pinch i k F a b = if i a = k b then F a b else 0 := by
  simp [pinch]

lemma split_pinch (F) : M.Split i k (M.pinch i k F) := by
  classical
  intro a b hab
  simp [pinch_apply, hab]

lemma piece_pinch (F) (c : C) :
    M.piece i k (M.pinch i k F) c = M.piece i k F c := by
  classical
  ext a b : 1
  simp [piece, pinch_apply, a.prop, b.prop]

namespace Split

variable {M i k t} {F G : M.Rect ι κ} {X : M.Sq ι}

lemma submatrix (h : M.Split i k F) {σ : Type} (f : τ → ι) (g : σ → κ) :
    M.Split (i ∘ f) (k ∘ g) (F.submatrix f g) :=
  fun _ _ => h _ _

lemma add (h : M.Split i k F) (h' : M.Split i k G) : M.Split i k (F + G) :=
  fun a b hab => by simp [h a b hab, h' a b hab]

lemma sub (h : M.Split i k F) (h' : M.Split i k G) : M.Split i k (F - G) :=
  fun a b hab => by simp [h a b hab, h' a b hab]

lemma neg (h : M.Split i k F) : M.Split i k (-F) :=
  fun a b hab => by simp [h a b hab]

lemma smul (h : M.Split i k F) (r : ℝ) : M.Split i k (r • F) :=
  fun a b hab => by simp [h a b hab]

lemma adj (h : M.Split i k F) : M.Split k i Fᴴ :=
  fun a b hab => by simp [h b a (Ne.symm hab)]

lemma mul [Fintype κ] {G : M.Rect κ τ} (h : M.Split i k F) (h' : M.Split k t G) :
    M.Split i t (F * G) := by
  intro a b hab
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases e : i a = k x
  · rw [h' x b (e ▸ hab), mul_zero]
  · rw [h a x e, zero_mul]

lemma rows {G : M.Rect τ κ} (h : M.Split i k F) (h' : M.Split t k G) :
    M.Split (Sum.elim i t) k (fromRows F G)
  | .inl _, b => h _ b
  | .inr _, b => h' _ b

lemma cols {G : M.Rect ι τ} (h : M.Split i k F) (h' : M.Split i t G) :
    M.Split i (Sum.elim k t) (fromCols F G)
  | a, .inl _ => h a _
  | a, .inr _ => h' a _

lemma attach {Y : M.Sq κ} (h : M.Split i i X) (h' : M.Split i k F) (hy : M.Split k k Y) :
    M.Split (Sum.elim i k) (Sum.elim i k) (M.attach X F Y)
  | .inl a, .inl b => h a b
  | .inl a, .inr b => h' a b
  | .inr a, .inl b => h'.adj a b
  | .inr a, .inr b => hy a b

lemma ext (h : M.Split i k F) (h' : M.Split i k G)
    (e : ∀ c, M.piece i k F c = M.piece i k G c) : F = G := by
  ext a b : 1
  by_cases hab : i a = k b
  · exact congrArg (fun X => X ⟨a, rfl⟩ ⟨b, hab.symm⟩) (e (i a))
  · rw [h a b hab, h' a b hab]

lemma pinch_eq (h : M.Split i k F) : M.pinch i k F = F :=
  (M.split_pinch i k F).ext h (M.piece_pinch _ _ _)

lemma hermitian (h : M.Split i i X) (hp : ∀ c, (M.piece i i X c).IsHermitian) :
    X.IsHermitian :=
  h.adj.ext h hp

lemma piece_mul [Fintype κ] [DecidableEq C] (h : M.Split i k F)
    (G : M.Rect κ τ) (t : τ → C) (c : C) :
    M.piece i t (F * G) c = M.piece i k F c * M.piece k t G c := by
  ext a b : 1
  simp only [piece, submatrix_apply, mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => k x = c), add_eq_left]
  exact Finset.sum_eq_zero (fun x _ => by rw [h _ _ (a.prop.symm ▸ Ne.symm x.prop), zero_mul])

variable [Fintype ι]

lemma inv (h : M.Split i i X) : M.Split i i (M.inv X) := by
  classical
  by_cases hx : IsUnit X
  · have : X * M.pinch i i (M.inv X) = M.eye _ := by
      refine (h.mul (M.split_pinch i i _)).ext (M.split_eye i) (fun c => ?_)
      rw [h.piece_mul, M.piece_pinch, ← h.piece_mul, M.mul_inv hx, M.eye_eq]
    rw [M.eye_eq] at this
    rw [M.inv_eq_of_mul_eq_one this]
    apply M.split_pinch
  rw [M.inv_eq, Ring.inverse_non_unit _ hx]
  exact M.split_zero i i
lemma piece_inv [DecidableEq C] (h : M.Split i i X) (hx : M.PD X) (c : C) :
    M.piece i i (M.inv X) c = M.inv (M.piece i i X c) := by
  classical
  symm
  apply M.inv_eq_of_mul_eq_one
  rw [← h.piece_mul, hx.mul_inv_eye, piece, M.eye_submatrix Subtype.val_injective, M.eye_eq]

lemma resp (h : M.Split i i X) (hf : M.Split i k F) : M.Split k k (M.resp X F) :=
  (M.split_eye k).sub ((hf.adj.mul h).mul hf)

lemma install [Fintype κ] (h : M.Split i i X) (hf : M.Split i k F) :
    M.Split i i (M.install X F) :=
  h.add (((h.mul hf).mul (h.resp hf).inv).mul (h.mul hf).adj)

variable [Fintype C]

lemma eval_piece [DecidableEq C] (h : M.Split i i X) (Y : M.Sq ι) :
    M.eval X Y = ∑ c, M.eval (M.piece i i X c) (M.piece i i Y c) := by
  simp only [M.eval_apply, ← h.piece_mul, tr_eq_sum]
  exact (Fintype.sum_fiberwise i (fun a => M.theta ((X * Y) a a))).symm

lemma pd (h : M.Split i i X) (hx : ∀ c, M.PD (M.piece i i X c)) : M.PD X := by
  classical
  refine M.pd_of_square (h.hermitian (fun c => (hx c).hermitian)) (fun x hne => ?_)
  rw [h.eval_piece]
  dsimp [piece]
  simp_rw [← M.square_comp]
  refine Finset.sum_pos' (fun c _ => (hx c).psd.eval_square_nonneg _) ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  exact ⟨i a, Finset.mem_univ _, (hx (i a)).eval_square_pos
    (fun hn => ha (congrFun hn ⟨a, rfl⟩))⟩

end Split

lemma pinch_submatrix {σ : Type} (f : τ → ι) (g : σ → κ) (F : M.Rect ι κ) :
    (M.pinch i k F).submatrix f g = M.pinch (i ∘ f) (k ∘ g) (F.submatrix f g) :=
  rfl

lemma pinch_attach (X : M.Sq ι) (B) (Y : M.Sq κ) :
    M.pinch (Sum.elim i k) (Sum.elim i k) (M.attach X B Y) =
      M.attach (M.pinch i i X) (M.pinch i k B) (M.pinch k k Y) := by
  classical
  ext (a|a) (b|b) : 1
  · rfl
  · rfl
  · simp [attach, pinch_apply, eq_comm, apply_ite (star)]
  · rfl

variable {M} [Fintype C] [Fintype ι] {X : M.Sq ι}

lemma PD.pinch (h : M.PD X) : M.PD (M.pinch i i X) := by
  refine (M.split_pinch i i X).pd (fun c => ?_)
  rw [M.piece_pinch]
  exact h.submatrix Subtype.val_injective

variable [Fintype κ] [Fintype τ] {i t}
lemma Split.extend_columns (hs : M.Split i i X) (h : M.PD X)
    {e : κ → ι} {B : M.Rect κ τ} (hb : M.Split (i ∘ e) t B)
    (hd : M.PD (X.submatrix e e - B*Bᴴ)) :
    ∃ F : M.Rect ι τ, M.Split i t F ∧ F.submatrix e id = B ∧ M.PD (X - F*Fᴴ) := by
  obtain ⟨G, hG, hu⟩ := h.extend_columns hd
  refine ⟨M.pinch i t G, M.split_pinch _ _ _, ?_, ?_⟩
  · rw [pinch_submatrix, hG, Function.comp_id, hb.pinch_eq]
  have hv : M.PD (M.attach X G (M.eye _)) := by simpa [M.pd_attach, schur]
  have hw := hv.pinch (Sum.elim i t)
  rw [pinch_attach, hs.pinch_eq, (M.split_eye t).pinch_eq] at hw
  simpa [M.pd_attach, schur] using hw

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
