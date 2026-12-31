module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Algebra

/-!
# Elementary loss operations and passive frames
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}

lemma Column.pad (h : Column A x) : Column A (Sum.elim x (0 : κ → Mat n)) := by
  rintro (i|i)
  · exact h _
  · exact A.zero_mem

lemma bump_probe (D : Sq n ι) (x : ι → Mat n) (a t s : ℝ) :
    bump a (augment a D x t) (.inr ()) s = augment a D x (t+s) := by
  classical
  ext (i|⟨⟩) (j|⟨⟩) : 1 <;>
    simp [bump, augment, attach, diagVal, add_div, add_smul]

lemma width_probe (D : Sq n ι) (x : ι → Mat n) (t : ℝ) (hn : 0 < n) (ha : a ≠ 0) :
    width a (augment a D x t) (.inr ()) = t :=
  width_diag hn ha t

def probeEquiv : ι ≃ Without (Sum.inr () : ι ⊕ Unit) where
  toFun i := ⟨.inl i, by simp⟩
  invFun
    | ⟨.inl i,_⟩ => i
    | ⟨.inr (),h⟩ => False.elim (h rfl)
  left_inv _ := rfl
  right_inv
    | ⟨.inl _,_⟩ => rfl
    | ⟨.inr (),h⟩ => False.elim (h rfl)

namespace Laws

variable [Fintype ι] (L : Laws A a V)
include L

lemma zero_of_width (h : Herm A D) (i : ι) (hi : width a D i ≤ 0) : V.v D = 0 := by
  obtain ⟨hn,hu⟩ := L.range h
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right hi)] at hu
  exact hu.antisymm hn

lemma envelope_bound (h : Herm A D) : V.v D ≤ envelope a D := by
  apply (L.range h).2.trans
  rw [envelope, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => le_max_right ..) (fun i _ => max_le ?_ (Real.exp_pos _).le)
  simpa using Real.add_one_le_exp (width a D i - 1)

lemma perm_loss (h : Herm A D) (hx : Column A x) (e : κ ≃ ι) (t : ℝ) :
    V.loss a (D.submatrix e e) (x ∘ e) t = V.loss a D x t := by
  have eq : augment a (D.submatrix e e) (x ∘ e) t =
      (augment a D x t).submatrix (Equiv.sumCongr e (Equiv.refl _)) (Equiv.sumCongr e (Equiv.refl _)) := by
    ext (i|i) (j|j) : 1 <;> rfl
  rw [Volume.loss, L.perm e h, eq, L.perm _ (h.augment hx a t)]
  rfl

lemma delete_probe (h : Herm A D) (hx : Column A x) (t : ℝ) :
    V.v (delete (augment a D x t) (.inr ())) = V.v D := by
  classical
  exact (L.perm probeEquiv ((h.augment hx a t).delete (.inr ()))).symm

lemma loss_mono (h : Herm A D) (hx : Column A x) : Monotone (V.loss a D x) := by
  intro s t hst
  have hh := L.width_diff (h.augment hx a s) (.inr ()) (sub_nonneg.mpr hst)
  rw [Volume.delta, bump_probe, add_sub_cancel, L.delete_probe h hx] at hh
  unfold Volume.loss
  linarith

lemma loss_at_zero (h : Herm A D) (hx : Column A x) : V.loss a D x 0 = 0 := by
  rw [Volume.loss, L.zero_of_width (h.augment hx a _) (.inr ()), zero_mul, sub_zero]
  exact (width_probe D x _ L.n_pos L.pos.ne').le

lemma loss_zero (h : Herm A D) {t : ℝ} (ht : 0 ≤ t) : V.loss a D 0 t = 0 := by
  rw [Volume.loss, L.split h ht, sub_self]

lemma loss_nonneg (h : Herm A D) (hx : Column A x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ V.loss a D x t :=
  (L.loss_at_zero h hx) ▸ L.loss_mono h hx ht

lemma lip : LocallyLipschitz (fun d : space A ι => V.v d.val) :=
  L.lipschitz.restrict

end Laws

/-- Append fixed spectators. -/
structure Frame (A : StarSubalgebra ℝ (Mat n)) (ι : Type) where
  κ : Type
  [fintype : Fintype κ]
  X : Rect n ι κ
  Y : Sq n κ
  hx : Over A X
  hy : Herm A Y

attribute [instance] Frame.fintype

namespace Frame

variable (F : Frame A ι)

def apply (d : space A ι) : space A (ι ⊕ F.κ) :=
  ((herm d).attach F.hx F.hy).vec

def eval (V : Volume n) (d : space A ι) : ℝ :=
  V.v (F.apply d).val

def loss (V : Volume n) (a : ℝ) (d : space A ι) (x : ι → Mat n) (t : ℝ) : ℝ :=
  V.loss a (F.apply d).val (Sum.elim x 0) t

def probe {x : ι → Mat n} (hx : Column A x) (a t : ℝ) : Frame A ι where
  κ := Unit
  X := col x
  Y := of fun _ _ => diagVal a t
  hx := hx.col
  hy := ((Herm.zero (ι := ι)).augment hx a t).submatrix Sum.inr

lemma shift (d e : space A ι) (r : ℝ) :
    (F.apply (d + r • e)).val = (F.apply d).val + r • attach e.val 0 0 := by
  ext (i|i) (j|j) : 1 <;> simp [apply,attach]

lemma same {d e : space A ι} (h : Same d.val e.val) :
    Same (F.apply d).val (F.apply e).val := by
  constructor
  · rintro (i|i)
    · exact h.1 i
    · rfl
  · rintro (i|i) (j|j) hij
    · exact h.2 i j fun hij' => hij (by rw [hij'])
    all_goals rfl

private def tailLin (A : StarSubalgebra ℝ (Mat n)) :
    space A ι →ₗ[ℝ] space A (ι ⊕ κ) where
  toFun d := ((herm d).attach Over.zero Herm.zero).vec
  map_add' d e := by
    apply Subtype.ext
    ext (i|i) (j|j) : 1 <;> simp [attach]
  map_smul' r d := by
    apply Subtype.ext
    ext (i|i) (j|j) : 1 <;> simp [attach]

variable [Fintype ι]

lemma lip_apply : LocallyLipschitz F.apply := by
  have he : F.apply = fun d => F.apply 0 + tailLin A d := by
    funext d
    apply Subtype.ext
    simpa [tailLin] using F.shift 0 d 1
  rw [he]
  exact ((LipschitzWith.const (F.apply 0)).add
    (tailLin (ι := ι) (κ := F.κ) A).toContinuousLinearMap.lipschitzWith).locallyLipschitz

lemma lip_eval (L : Laws A a V) : LocallyLipschitz (F.eval V) :=
  L.lip.comp F.lip_apply

end Frame

lemma Laws.lip_loss [Fintype ι] (L : Laws A a V) (hx : Column A x) (t : ℝ) :
    LocallyLipschitz (fun d : space A ι => V.loss a d.val x t) := by
  have ht : LocallyLipschitz (fun d : space A ι => t * V.v d.val) :=
    (ContinuousLinearMap.lsmul ℝ ℝ t).lipschitzWith.locallyLipschitz.comp (L.lip (ι := ι))
  exact ht.sub ((Frame.probe hx a t).lip_eval L)

namespace Frame

def null (A : StarSubalgebra ℝ (Mat n)) (ι : Type) : Frame A ι :=
  { κ := Empty, X := 0, Y := 0, hx := .zero, hy := .zero }

private lemma eq_null (d : space A ι) :
    ((null A ι).apply d).val =
      d.val.submatrix (Equiv.sumEmpty _ Empty) (Equiv.sumEmpty _ Empty) := by
  ext (i|i) (j|j) : 1
  · rfl
  · exact Empty.elim j
  · exact Empty.elim i
  · exact Empty.elim i

variable [Fintype ι]

lemma eval_null (L : Laws A a V) (d : space A ι) :
    (null A ι).eval V d = V.v d.val := by
  rw [eval, eq_null]
  exact L.perm _ (herm d)

lemma loss_null (L : Laws A a V) (d : space A ι) (hx : Column A x) (t : ℝ) :
    (null A ι).loss V a d x t = V.loss a d.val x t := by
  rw [loss, eq_null]
  have he : Sum.elim x 0 = x ∘ Equiv.sumEmpty _ Empty := by
    apply funext; rintro (i|i)
    · rfl
    · exact Empty.elim i
  change V.loss a _ (Sum.elim x (0 : Empty → Mat n)) t = _
  rw [he]
  exact L.perm_loss (herm d) hx _ _

end Frame

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
