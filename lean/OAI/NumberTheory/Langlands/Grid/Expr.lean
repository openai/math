module

public import OAI.NumberTheory.Langlands.Grid.GridGen

/-!
Tools for bounded lattice expressions.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Grid.Expr

variable {ι κ δ : Type*}

open Classical in
/-- Variables occurring. -/
def inks : Expr ι → Finset ι
  | var i => {i}
  | top | bot => ∅
  | sup p q | inf p q => p.inks ∪ q.inks

@[simp] lemma inks_var (i : ι) : (var i).inks = {i} := rfl
@[simp] lemma inks_top : (top : Expr ι).inks = ∅ := rfl
@[simp] lemma inks_bot : (bot : Expr ι).inks = ∅ := rfl
@[simp] lemma inks_sup [DecidableEq ι] (p q : Expr ι) :
    (sup p q).inks = p.inks ∪ q.inks := by rw [inks]; ext; simp
@[simp] lemma inks_inf [DecidableEq ι] (p q : Expr ι) :
    (inf p q).inks = p.inks ∪ q.inks := by rw [inks]; ext; simp

@[simp] def inlay (f : ι → Expr κ) : Expr ι → Expr κ
  | var i => f i
  | top => top
  | bot => bot
  | sup p q => sup (p.inlay f) (q.inlay f)
  | inf p q => inf (p.inlay f) (q.inlay f)

@[simp] lemma inlay_var (p : Expr ι) : p.inlay var = p := by induction p <;> simp_all

lemma inlay_inlay (p : Expr ι) (f : ι → Expr κ) (g : κ → Expr δ) :
    (p.inlay f).inlay g = p.inlay (fun i => (f i).inlay g) := by induction p <;> simp_all

lemma inks_inlay [DecidableEq κ] (p : Expr ι) (f : ι → Expr κ) :
    (p.inlay f).inks = p.inks.biUnion (fun i => (f i).inks) := by
  classical
  induction p <;> simp_all [Finset.union_biUnion]

lemma inlay_congr (p : Expr ι) {f g : ι → Expr κ} (h : ∀ i ∈ p.inks, f i = g i) :
    p.inlay f = p.inlay g := by
  classical
  induction p with
  | sup p q hp hq | inf p q hp hq =>
    simp [hp (fun i hi => h i (by simp [hi])), hq (fun i hi => h i (by simp [hi]))]
  | var => exact h _ (by simp)
  | _ => rfl

def paint (f : ι → κ) (p : Expr ι) : Expr κ := p.inlay (fun i => var (f i))

section
variable (f : ι → κ) (p q : Expr ι)

@[simp] lemma paint_var (i : ι) : (var i).paint f = var (f i) := rfl
@[simp] lemma paint_top : top.paint f = top := rfl
@[simp] lemma paint_bot : bot.paint f = bot := rfl
@[simp] lemma paint_sup : (sup p q).paint f = sup (p.paint f) (q.paint f) := rfl
@[simp] lemma paint_inf : (inf p q).paint f = inf (p.paint f) (q.paint f) := rfl

@[simp] lemma paint_id : p.paint id = p := p.inlay_var
@[simp] lemma inks_paint [DecidableEq κ] : (p.paint f).inks = p.inks.image f := by
  classical
  induction p <;> simp_all [Finset.image_union]

lemma inlay_paint (g : κ → Expr δ) :
    (p.paint f).inlay g = p.inlay (g ∘ f) := p.inlay_inlay _ _

lemma paint_paint (g : κ → δ) :
    (p.paint f).paint g = p.paint (g ∘ f) := p.inlay_inlay _ _

lemma paint_congr {f g : ι → κ} (h : ∀ i ∈ p.inks, f i = g i) : p.paint f = p.paint g :=
  p.inlay_congr (fun i hi => congrArg var (h i hi))

end

lemma exists_paint (p : Expr ι) (f : κ → ι) (h : ∀ i ∈ p.inks, i ∈ Set.range f) :
    ∃ q : Expr κ, q.paint f = p := by
  classical
  choose g hg using h
  let u := fun i => if hi : i ∈ p.inks then var (g i hi) else bot
  refine ⟨p.inlay u, ?_⟩
  unfold paint
  rw [inlay_inlay]
  exact (p.inlay_congr (g := var) (fun i hi => by simp [u, hi, hg])).trans p.inlay_var

lemma exists_inks (p : Expr ι) :
    ∃ q : Expr ↥p.inks, q.paint Subtype.val = p :=
  p.exists_paint _ (fun i hi => ⟨⟨i,hi⟩,rfl⟩)

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

@[simp] lemma eval_inlay (p : Expr ι) (f : ι → Expr κ) (x : κ → L) :
    (p.inlay f).eval x = p.eval (fun i => (f i).eval x) := by induction p <;> simp_all

@[simp] lemma eval_paint (p : Expr ι) (f : ι → κ) (x : κ → L) :
    (p.paint f).eval x = p.eval (fun i => x (f i)) := p.eval_inlay _ _

lemma eval_rel_inks (p : Expr ι) (R : L → M → Prop) (top : R ⊤ ⊤) (bot : R ⊥ ⊥)
    (sup : ∀ {a b y z}, R a y → R b z → R (a ⊔ b) (y ⊔ z))
    (inf : ∀ {a b y z}, R a y → R b z → R (a ⊓ b) (y ⊓ z))
    {x : ι → L} {y : ι → M} (h : ∀ i ∈ p.inks, R (x i) (y i)) :
    R (p.eval x) (p.eval y) := by
  classical
  induction p with
  | var => exact h _ (by simp)
  | top => exact top
  | bot => exact bot
  | sup _ _ hp hq =>
    exact sup (hp (fun i hi => h i (by simp [hi]))) (hq (fun i hi => h i (by simp [hi])))
  | inf _ _ hp hq =>
    exact inf (hp (fun i hi => h i (by simp [hi]))) (hq (fun i hi => h i (by simp [hi])))

lemma eval_congr_inks (p : Expr ι) {x y : ι → L} (h : ∀ i ∈ p.inks, x i = y i) :
    p.eval x = p.eval y :=
  p.eval_rel_inks (· = ·) rfl rfl (congrArg₂ _) (congrArg₂ _) h

lemma eval_mono_inks (p : Expr ι) {x y : ι → L} (h : ∀ i ∈ p.inks, x i ≤ y i) :
    p.eval x ≤ p.eval y :=
  p.eval_rel_inks (· ≤ ·) le_rfl le_rfl sup_le_sup inf_le_inf h

end OAI.NumberTheory.Langlands.Grid.Expr
