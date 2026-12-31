module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Book
public import OAI.NumberTheory.Langlands.LeadingSubobject
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Additive amounts, including signed amounts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

variable {M : Ac.{0}} [Abel M] {w d : M → ℝ} {X Y : M}

namespace IsAdditive

lemma zero (h : IsAdditive d) : d 0 = 0 := by
  have hs : ShortExactA (aid (0 : M)) (0 : Mor 0 0) := {
    monic := fun _ _ _ => Subsingleton.elim ..
    epic := fun _ => ⟨0, Subsingleton.elim ..⟩
    exact := ExactA.iff_range.mpr (by simp)
  }
  linarith only [h hs]

-- Use length equalities by taking a flat order on the values (so positivity is automatic).
private def Amount := ℝ

private instance : AddCommMonoid Amount := inferInstanceAs (AddCommMonoid ℝ)

private instance : PartialOrder Amount where
  le a b := a = 0 ∨ a = b
  lt a b := (a = 0 ∨ a = b) ∧ ¬(b = 0 ∨ b = a)
  le_refl _ := Or.inr rfl
  le_trans a b c := by
    rintro (rfl | rfl) h
    · exact Or.inl rfl
    · exact h
  le_antisymm a b := by rintro (h|h) (k|k) <;> subst_vars <;> rfl

private def signed (h : IsAdditive d) : Length M Amount where
  toFun := d
  zero := h.zero
  add s := h s
  nonneg _ := Or.inl rfl

lemma iso (h : IsAdditive d) (e : IsoA X Y) : d X = d Y := h.signed.iso e

lemma push (h : IsAdditive d) {g : Mor X Y} (hg : g.Monic) (U : Sb X) :
    d (g.push U).obj = d U.obj :=
  h.signed.sb_push_monic hg U

lemma push_quot (h : IsAdditive d) (e : IsoA X Y) (U : Sb X) :
    d (e.hom.push U).quot = d U.quot := by
  linarith only [h.iso e, h U.short, h (e.hom.push U).short, h.push e.hom_monic U]

lemma top (h : IsAdditive d) (X) : d (⊤ : Sb X).obj = d X := h.signed.sb_top X

lemma bot (h : IsAdditive d) (X) : d (⊥ : Sb X).obj = 0 := h.signed.sb_bot X

/-- Amount on a quotient slice. -/
lemma slice (h : IsAdditive d) {U V : Sb X} (hle : U ≤ V) :
    d V.obj - d U.obj = d (U.proj.push V).obj := by
  have ha : d (U.proj.push V).obj + d (V ⊓ U.proj.ker).obj = d V.obj :=
    h.signed.sb_push_add _ _
  rw [U.ker_proj, inf_eq_right.mpr hle] at ha
  exact sub_eq_iff_eq_add.mpr ha.symm

/-- Choose a cut in the interval, given one in the quotient slice. -/
lemma splice {U V : Sb X} (hle : U ≤ V) (S : Sb (U.proj.push V).obj) :
    ∃ T : Sb X, U ≤ T ∧ T ≤ V ∧
      ∀ d, IsAdditive d → d T.obj - d U.obj = d S.obj := by
  let W := U.proj.push V
  have hl : U ≤ U.proj.pull (W.incl.push S) := by
    simpa using U.proj.ker_le_pull (W.incl.push S)
  refine ⟨_,hl, ?_, fun d h => ?_⟩
  · have hw : W.incl.push S ≤ W := by simpa using W.incl.push_mono (show S ≤ ⊤ from le_top)
    exact (U.proj.pull_mono hw).trans (by
      rw [show W = U.proj.push V from rfl, Mor.pull_push, U.ker_proj, sup_eq_left.mpr hle])
  · rw [h.slice hl, U.proj_epic.push_pull, h.push W.incl_monic]

lemma modular (h : IsAdditive d) (U V : Sb X) :
    d (U ⊔ V).obj + d (U ⊓ V).obj = d U.obj + d V.obj :=
  h.signed.modular _ _

variable {I : Type} [Fintype I]

lemma sum_obj (h : IsAdditive d) (Z : I → M) : d (bipro Z) = ∑ i, d (Z i) :=
  h.signed.apply_bipro Z

lemma sum_prodPi (h : IsAdditive d) {Z : I → M} (U : ∀ i, Sb (Z i)) :
    d (Sb.prodPi U).obj = ∑ i, d (U i).obj :=
  h.signed.sb_prodPi U

lemma sum_head (h : IsAdditive d) {Z : I → M} (U : Sb (bipro Z)) (o : LinearOrder I) :
    ∑ i, d (U.head o i).obj = d U.obj :=
  h.signed.sum_sb_head U o

lemma sum_head_quot (h : IsAdditive d) {Z : I → M} (U : Sb (bipro Z)) (o : LinearOrder I) :
    ∑ i, d (U.head o i).quot = d U.quot := by
  have q {X} (V : Sb X) : d V.quot = d X - d V.obj := by rw [eq_sub_iff_add_eq', ← h V.short]
  simp only [q]
  rw [Finset.sum_sub_distrib, h.sum_head, h.sum_obj]

end IsAdditive

variable {H S : ℝ}

lemma Between.iso (h : Between w d H S X) (hw : IsAdditive w) (hd : IsAdditive d)
    (e : IsoA X Y) : Between w d H S Y where
  upper U := by
    simpa only [hd.push e.inv_monic, hw.push e.inv_monic] using h.upper (e.inv.push U)
  lower U := by
    simpa only [hd.push_quot, hw.push_quot] using h.lower (e.symm.hom.push U)

lemma TailBound.iso {v} (h : TailBound w d H S v X)
    (hw : IsAdditive w) (hd : IsAdditive d) (e : IsoA X Y) :
    TailBound w d H S v Y where
  toBetween := h.toBetween.iso hw hd e
  tail U := by
    simpa only [hd.push_quot, hw.push_quot, hw.iso e] using h.tail (e.symm.hom.push U)

lemma Between.sum {I : Type} [Finite I] {Z : I → M} (h : ∀ i, Between w d H S (Z i))
    (hw : IsAdditive w) (hd : IsAdditive d) :
    Between w d H S (bipro Z) := by
  let := Fintype.ofFinite I
  let o := LinearOrder.lift' _ (Fintype.equivFin I).injective
  constructor
  · intro U
    rw [← hd.sum_head U o, ← hw.sum_head U o, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).upper _
  · intro U
    rw [← hd.sum_head_quot U o, ← hw.sum_head_quot U o, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).lower _

variable {D : Ac.{0}} [Abel D]

lemma IsAdditive.comp (h : IsAdditive d) {f : AF D M} (hf : f.Exact) :
    IsAdditive (fun Y => d (f Y)) :=
  fun _ _ _ _ _ s => h (hf s)

lemma IsAdditive.image (h : IsAdditive d) {f : AF D M} (hf : f.Exact) {X : D} (U : Sb X) :
    d (f.sub U).obj = d (f U.obj) :=
  (h.iso (hf.leftExact.objComp_isIso U).iso).symm

open scoped Ac

variable {C : Ac.{0}} [Tensor C] [Tensor D] [Measured D]
variable (f : TFun C D) (W : Backstage C M)

def wt (X : C) : ℝ := len D (f X)

def activeWt (Y : M) : ℝ := wt f (W.see Y)

omit [Tensor D] in
lemma len_add : IsAdditive (len D) :=
  fun _ _ _ _ _ s => (len D).add s

lemma wt_nonneg (X : C) : 0 ≤ wt f X := (len D).nonneg _

lemma wt_iso {X Y : C} (e : IsoA X Y) : wt f X = wt f Y :=
  (len D).iso (f.iso e)

lemma wt_add [Abel C] (hf : f.Exact) : IsAdditive (wt f) :=
  len_add.comp hf

omit [Abel M] in
lemma activeWt_nonneg (X : M) : 0 ≤ activeWt f W X := wt_nonneg _ _

lemma activeWt_add [Abel C] (hf : f.Exact) (hw : W.Good) : IsAdditive (activeWt f W) :=
  (wt_add f hf).comp hw.see_exact

variable [TensorMeasured D]

lemma wt_unit : wt f (tUnit C) = 1 :=
  ((len D).iso f.unit.symm).trans (len_tUnit D)

lemma wt_tensor (X Y : C) : wt f (X ⊗ₒ Y) = wt f X * wt f Y :=
  ((len D).iso (f.mul X Y).symm).trans (len_tObj ..)

lemma activeWt_functional [Abel C] (hf : f.Exact) (hw : W.Good) :
    Functional W (wt f) (activeWt f W) :=
  ⟨activeWt_add _ _ hf hw, fun X Y => (wt_iso _ (W.over X Y)).trans (wt_tensor ..)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
