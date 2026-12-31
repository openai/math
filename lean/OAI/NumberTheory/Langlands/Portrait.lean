module

public import OAI.NumberTheory.Langlands.CTensor

/-!
# Portraits

A portrait of a point in a cell identifies the point with a specific formal
bundle. Intended for taking logarithms, or depicting arrows and passing to residue.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

open scoped Ac
open Finish

universe u
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}
variable {L : LForm P} {M : LForm Q} {N : LForm R}
variable {x x' : L.Cell} {y : M.Cell} {z : N.Cell}

/-- A specific formal bundle presenting a point of the cell. -/
@[ext] structure Portrait (x : L.Cell) (A : FB C) where
  iso : IsoA (gen C A) P
  ok : Finish.mk (LForm.ofIso A iso) = x.val

namespace Portrait

open CategoryTheory.Langlands

def base (A : FB C) : Portrait (L := LForm.base A) 0 A := ⟨.refl _, rfl⟩

variable (a : Portrait x A) (b : Portrait y B) (c : Portrait z D)

def form : LForm P := LForm.ofIso A a.iso

theorem mk_form : Finish.mk a.form = x.val := a.ok

def chart : a.form.Chart A := ⟨a.iso,rfl⟩

theorem exists_iff :
    (∃ A, Nonempty (Portrait x A)) ↔ ∃ L : LForm P, Finish.mk L = x.val :=
  ⟨fun ⟨_,a⟩ => a.elim fun b => ⟨_,b.mk_form⟩,
   fun ⟨L,h⟩ => ⟨_,⟨⟨L.chart.iso, by rw [L.chart.ok, h]⟩⟩⟩⟩


variable {f : Mor P Q} {g : Mor Q R}

theorem integral_iff :
    CForm.Integral x.val y.val f ↔ a.form.Integral b.form f := by
  rw [← a.mk_form, ← b.mk_form, CForm.integral_mk]

def lift (h : CForm.Integral x.val y.val f) : Mor A B :=
  ((a.integral_iff b).mp h).lift a.chart b.chart

theorem gen_lift (h : CForm.Integral x.val y.val f) :
    (gen C).map (a.lift b h) ≫ₐ b.iso.hom = a.iso.hom ≫ₐ f :=
  LForm.Integral.gen_lift a.chart b.chart _

theorem lift_eq (h : CForm.Integral x.val y.val f) (u : Mor A B) :
    a.lift b h = u ↔ (gen C).map u ≫ₐ b.iso.hom = a.iso.hom ≫ₐ f :=
  LForm.Integral.lift_eq a.chart b.chart _ u

theorem lift_seq (h : CForm.Integral x.val y.val f) (k : CForm.Integral y.val z.val g) :
    a.lift b h ≫ₐ b.lift c k = a.lift c (h.seq k) :=
  (LForm.Integral.lift_seq a.chart b.chart c.chart _ _).symm

/-- Arrow depicted by an order. -/
def inc (b : Portrait x' B) (h : x ≤ x') : Mor A B :=
  a.lift b ((CForm.integral_aid ..).mpr h)

theorem gen_inc (b : Portrait x' B) (h : x ≤ x') :
    (gen C).map (a.inc b h) ≫ₐ b.iso.hom = a.iso.hom := by
  rw [inc, gen_lift, Mor.seq_aid]

theorem inc_eq (b : Portrait x' B) (h : x ≤ x') (u : Mor A B) :
    a.inc b h = u ↔ (gen C).map u ≫ₐ b.iso.hom = a.iso.hom := by
  rw [inc, lift_eq, Mor.seq_aid]

@[simp] theorem inc_refl : a.inc a le_rfl = aid A := by rw [inc_eq]; simp

theorem inc_trans {x'' : L.Cell} (b : Portrait x' B) (c : Portrait x'' D)
    (h : x ≤ x') (k : x' ≤ x'') :
    a.inc b h ≫ₐ b.inc c k = a.inc c (h.trans k) := by
  rw [eq_comm, inc_eq, AF.map_seq, Mor.seq_assoc, gen_inc, gen_inc]

def move {L' : LForm Q} {y : L'.Cell} (e : IsoA P Q)
    (h : CForm.reframe e x.val = y.val) : Portrait y A where
  iso := a.iso.trans e
  ok := by rw [← LForm.reframe_ofIso, ← CForm.reframe_mk, a.ok, h]

def shift (t : ℝ) : Portrait (BT.shift x t) A where
  iso := (a.chart.shift t).iso
  ok := by
    rw [(a.chart.shift t).ok, EBT.Cell.val_shift, ← a.mk_form]
    simp

theorem shift_hom (t : ℝ) :
    (a.shift t).iso.hom = a.iso.hom ≫ₐ (tauIso t P).inv :=
  rfl

theorem inc_shift {t : ℝ} (ht : 0 ≤ t) :
    a.inc (a.shift t) (le_shift _ ht) = tau t A := by
  rw [inc_eq, shift_hom, gen_tau, ← Mor.seq_assoc, tau_nat,
    Mor.seq_assoc, ← tauIso_hom ht, IsoA.hom_inv, Mor.seq_aid]

theorem inc_shift_shift (b : Portrait x' B) (h : x ≤ x') (t : ℝ) :
    (a.shift t).inc (b.shift t) (shift_mono_left t h) = a.inc b h := by
  rw [inc_eq, shift_hom, shift_hom, ← Mor.seq_assoc, gen_inc]

def change (b : Portrait x B) : IsoA A B where
  hom := a.inc b le_rfl
  inv := b.inc a le_rfl
  hom_inv := by rw [inc_trans, inc_refl]
  inv_hom := by rw [inc_trans, inc_refl]

theorem gen_change (b : Portrait x B) :
    (gen C).map (a.change b).hom ≫ₐ b.iso.hom = a.iso.hom :=
  gen_inc a b le_rfl

def bridge (e : IsoA P Q) (h : CForm.reframe e x.val = y.val) : IsoA A B :=
  (a.move e h).change b

theorem gen_bridge (e : IsoA P Q) (h : CForm.reframe e x.val = y.val) :
    (gen C).map (a.bridge b e h).hom ≫ₐ b.iso.hom = a.iso.hom ≫ₐ e.hom :=
  gen_change ..


theorem form_le (b : Portrait x' B) (h : x ≤ x') : a.form ≤ b.form :=
  ((LForm.le_iff ..).mpr ((a.integral_iff b).mp ((CForm.integral_aid ..).mpr h)))

/-- The displacement call is read from the inclusion on a single window. -/
theorem rk_inc (b : Portrait x' B) (h : x ≤ x') {d : ℝ} (hd : 0 ≤ d) :
    (len C).rk ((win d).map (a.inc b h)) = gap x (BT.shift x' (-d)) := by
  have h' := a.form_le b h
  change (len C).sb (((win d).map (LForm.leMap a.chart b.chart h')).range) = _
  rw [← b.chart.slice_eq h' a.chart, EBT.Cell.gap_eq, EBT.Cell.val_shift, ← a.mk_form,
    ← b.mk_form]
  simp
  have e := b.chart.egap_put (BL.ofSb (b.chart.slice h' d)) ((BL.base B).move (-d))
  rw [b.chart.put_slice _ hd, b.chart.put_move, b.chart.put_base, LForm.egap_sup,
    Length.bGap_ofSb] at e
  rw [e, ENNReal.toReal_ofReal ((len C).sb_nonneg _)]

private theorem congr_slice (e : Portrait x A) (S T : LForm P)
    (hs : S ≤ e.form) (ht : T ≤ e.form) (h : S = T) (d : ℝ) :
    e.chart.slice hs d = e.chart.slice ht d := by
  subst T; rfl

theorem range_inc (b : Portrait x' B) (h : x ≤ x') (d : ℝ) :
    ((win d).map (a.inc b h)).range = b.chart.slice (a.form_le b h) d :=
  (b.chart.slice_eq _ a.chart d).symm

theorem sup_range {o : L.Cell} {E : FB C} (b : Portrait x' B)
    (c : Portrait (x ⊔ x') D) (e : Portrait o E) (h : x ≤ o) (k : x' ≤ o) (d : ℝ) :
    ((win d).map (c.inc e (sup_le h k))).range =
      ((win d).map (a.inc e h)).range ⊔ ((win d).map (b.inc e k)).range := by
  rw [range_inc, range_inc, range_inc, ← LForm.Chart.slice_sup]
  apply congr_slice
  apply isometry_mk.injective
  rw [c.mk_form, ← sup_mk, a.mk_form, b.mk_form]
  rfl

variable [LocalCore C] [SemTensor C] [TailTensor C]

def tensor : Portrait (LForm.Cell.tensor x y) (A ⊗ₒ B) where
  iso := (a.iso.tensor b.iso : IsoA (gen C A ⊗ₒ gen C B) _)
  ok := by
    rw [LForm.Cell.val_tensor, ← a.ok, ← b.ok, CForm.tensor_mk, LForm.tensor_ofIso]

theorem tensor_hom :
    (a.tensor b).iso.hom = (a.iso.hom ⊗ₐ b.iso.hom : Mor (gen C A ⊗ₒ gen C B) _) :=
  rfl

theorem inc_tensor {E : FB C} {y' : M.Cell} (c : Portrait x' D) (e : Portrait y' E)
    (h : x ≤ x') (k : y ≤ y') (l) :
    (a.tensor b).inc (c.tensor e) l = a.inc c h ⊗ₐ b.inc e k := by
  rw [inc_eq, gen_tensor, tensor_hom, tensor_hom, ← tMap_seq, gen_inc, gen_inc]

end Portrait
end OAI.NumberTheory.Langlands
