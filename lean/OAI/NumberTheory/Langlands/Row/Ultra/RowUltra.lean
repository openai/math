module

public import OAI.NumberTheory.Langlands.LMSRows
public import OAI.NumberTheory.Langlands.Row.Ultra.RowScale
public import OAI.NumberTheory.Langlands.UFrame.ProdTensor

/-!
# Rows on an ultraproduct

The grades are pairs of a germ of grades and a dimension scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Row.Ultra
open Filter Topology
open scoped Ac

variable {I : Type*} {U : UFrame I} {C : I → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
local notation "D" => U.prodCat C
variable {a b : ∀ i, Row (C i)}

abbrev Grade (U : UFrame I) (C : I → Ac) [∀ i, Tensor (C i)] [∀ i, Rows (C i)] :=
  U.Germ (fun i => Rows.Grade (C i)) × Scale U

def HasRow (a : ∀ i, Row (C i)) (g : Grade U C) (X : D) : Prop :=
  U.cls (fun i => (a i).grade) = g.1 ∧
  ∀ᶠ i in U.f, (a i).obj = X.atU i

def HasDim (g : Grade U C) (X : D) (r : ℝ) : Prop :=
  0 < r ∧ ∃ a, HasRow a g X ∧ g.2.Lim (fun i => (a i).dim) r

variable {g h : Grade U C} {X Y : U.prodCat C} {r s : ℝ}

lemma HasRow.one : HasRow (fun _ => 1) 1 (tUnit D) :=
  ⟨rfl, .of_forall fun _ => rfl⟩

lemma HasRow.same (ha : HasRow a g X) (hb : HasRow b g Y) :
    ∀ᶠ i in U.f, (a i).Same (b i) :=
  U.cls_eq.mp (ha.1.trans hb.1.symm)

lemma HasRow.iff (ha : HasRow a g X) : HasRow b g X ↔ ∀ᶠ i in U.f, a i = b i := by
  constructor
  · intro hb
    filter_upwards [ha.2, hb.2, ha.same hb] with i h k e
    exact Row.ext (h.trans k.symm) e
  · intro h
    refine ⟨Eq.trans (U.cls_eq.mpr ?_) ha.1, ?_⟩
    · filter_upwards [h] with i e using congrArg Row.grade e.symm
    · filter_upwards [h, ha.2] with i e k using e ▸ k

lemma HasRow.mul (ha : HasRow a g X) (hb : HasRow b h Y) :
    HasRow (fun i => a i * b i) (g * h) (X ⊗ₒ Y) := by
  refine ⟨?_, ?_⟩
  · rw [Prod.fst_mul, ← ha.1, ← hb.1]
    rfl
  · filter_upwards [ha.2, hb.2] with i e f
    rw [obj_mul, e, f, U.tObj_atU]

lemma HasRow.sum (ha : HasRow a g X) (hb : HasRow b g Y) (h : ∀ i, (a i).Same (b i)) :
    HasRow (fun i => (h i).sum) g (bip X Y) := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ha.2, hb.2] with i e f
  rw [obj_sum, e, f, U.bip_atU]

lemma HasDim.lim (hr : HasDim g X r) (ha : HasRow a g X) :
    g.2.Lim (fun i => (a i).dim) r := by
  obtain ⟨b, hb, h⟩ := hr.2
  apply h.congr
  filter_upwards [hb.iff.mp ha] with i e using congrArg Row.dim e

lemma HasDim.unique (hr : HasDim g X r) (hs : HasDim g X s) : r = s := by
  obtain ⟨a, ha, h⟩ := hr.2
  exact h.unique (hs.lim ha)

lemma HasDim.one : HasDim 1 (tUnit D) 1 :=
  ⟨zero_lt_one, _, .one, Scale.lim_one_iff.mpr (by simp)⟩

lemma HasDim.mul (hr : HasDim g X r) (hs : HasDim h Y s) :
    HasDim (g * h) (X ⊗ₒ Y) (r * s) := by
  obtain ⟨a, ha, h⟩ := hr.2
  obtain ⟨b, hb, k⟩ := hs.2
  exact ⟨mul_pos hr.1 hs.1, _, ha.mul hb, by simpa using h.mul k⟩

lemma HasRow.exists_same (ha : HasRow a g X) (hb : HasRow b g Y) :
    ∃ c, HasRow c g Y ∧ ∀ i, (a i).Same (c i) := by
  classical
  refine ⟨fun i => if (a i).Same (b i) then b i else a i, hb.iff.mpr ?_, fun i => ?_⟩
  · filter_upwards [ha.same hb] with i h using (ite_eq_left h).symm
  · dsimp only
    split <;> [assumption; rfl]

lemma HasDim.sum (hr : HasDim g X r) (hs : HasDim g Y s) :
    HasDim g (bip X Y) (r + s) := by
  obtain ⟨a, ha, h⟩ := hr.2
  obtain ⟨b, hb, _⟩ := hs.2
  obtain ⟨c, hc, e⟩ := ha.exists_same hb
  exact ⟨add_pos hr.1 hs.1, _, ha.sum hc e, by simpa using h.add (hs.lim hc)⟩

lemma HasDim.iso (hr : HasDim g X r) (hs : HasDim g Y s) (e : IsoA X Y) : r = s := by
  obtain ⟨a, ha, h⟩ := hr.2
  obtain ⟨b, hb, k⟩ := hs.2
  refine h.unique (k.congr ?_)
  filter_upwards [ha.2, hb.2, ha.same hb, (U.atU_isIso _).mp e.hom_isIso] with i p q hi he
  obtain ⟨f⟩ : Nonempty (IsoA (a i).obj (b i).obj) := by rw [p, q]; exact ⟨he.iso⟩
  exact (Iso.dim_eq (A := a i) (B := b i) ⟨f, hi⟩).symm

def weight (g : Grade U C) (X : D) : ℝ := Classical.epsilon (HasDim g X)

lemma hasDim (h : ∃ r, HasDim g X r) : HasDim g X (weight g X) :=
  Classical.epsilon_spec h

lemma HasDim.weight_eq (h : HasDim g X r) : weight g X = r :=
  (hasDim ⟨_, h⟩).unique h

instance rows : Rows D where
  Grade := Grade U C
  Active g X := ∃ r, HasDim g X r
  active_one := ⟨_, .one⟩
  active_mul hx hy := ⟨_, (hasDim hx).mul (hasDim hy)⟩
  active_sum hx hy := ⟨_, (hasDim hx).sum (hasDim hy)⟩
  dim := weight
  dim_pos hx := (hasDim hx).1
  dim_one := HasDim.one.weight_eq
  dim_mul hx hy := ((hasDim hx).mul (hasDim hy)).weight_eq
  dim_sum hx hy := ((hasDim hx).sum (hasDim hy)).weight_eq
  dim_iso hx hy := (hasDim hx).iso (hasDim hy)

lemma hasDim_row (A : Row D) : HasDim A.grade A.obj A.dim := hasDim A.active

/-- Representatives of an ultraproduct row. -/
def Rep (a : ∀ i, Row (C i)) (A : Row D) : Prop := HasRow a A.grade A.obj

variable {A B : Row (U.prodCat C)}

lemma surj (A : Row D) : ∃ a, Rep a A := by
  obtain ⟨a, ha, _⟩ := (hasDim_row A).2
  exact ⟨_, ha⟩

lemma Rep.same (ha : Rep a A) (hb : Rep b B) (h : A.Same B) :
    ∀ᶠ i in U.f, (a i).Same (b i) :=
  HasRow.same ha (h.grade_eq.symm ▸ hb : HasRow _ _ B.obj)

lemma Rep.lim (ha : Rep a A) : Scale.Lim A.grade.2 (fun i => (a i).dim) A.dim :=
  (hasDim_row A).lim ha

lemma Rep.ratio (ha : Rep a A) (hb : Rep b B) (h : A.Same B) :
    Tendsto (fun i => (a i).dim / (b i).dim) U.f (𝓝 (A.dim / B.dim)) :=
  ha.lim.ratio (h.grade_eq.symm ▸ hb.lim) B.dim_ne_zero

lemma Rep.sum (ha : Rep a A) (hb : Rep b B) (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    Rep (fun i => (g i).sum) h.sum :=
  HasRow.sum ha (h.grade_eq.symm ▸ hb) g

lemma Rep.same_iso (ha : Rep a A) (hb : Rep b B) (h : A.dim = B.dim)
    (he : ∀ᶠ i in U.f, Nonempty ((a i).Iso (b i))) : A.Same B := by
  apply Prod.ext
  · rw [← ha.1, ← hb.1, U.cls_eq]
    exact he.mono fun _ ⟨f⟩ => f.same
  · apply ha.lim.scale_unique _ A.dim_ne_zero
    rw [h]
    exact hb.lim.congr (he.mono fun _ ⟨f⟩ => f.dim_eq.symm)

variable (U) in
lemma row_of (a : ∀ i, Row (C i)) (r : ℝ) (hr : 0 < r) :
    ∃ A : Row D, Rep a A ∧ A.dim = r := by
  obtain ⟨d, hd⟩ := Scale.lim_exists (U := U) (fun i => (a i).dim_pos) hr
  let g : Grade U C := (U.cls (fun i => (a i).grade), d)
  let X := U.prodObj C (fun i => (a i).obj)
  have ha : HasRow a g X := ⟨rfl, .of_forall fun _ => rfl⟩
  have h : HasDim g X r := ⟨hr, a, ha, hd⟩
  exact ⟨⟨X, g, r, h⟩, ha, h.weight_eq⟩

end OAI.NumberTheory.Langlands.Row.Ultra
