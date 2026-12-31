module

public import OAI.NumberTheory.Langlands.LForm.LLattice

/-!
# Shifting forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace LForm

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B Z : FB C}

variable (L : LForm P) (M : LForm Q)

/-- Shift a form; positive direction enlarges. -/
def shift (t : ℝ) : LForm P := L.reframe (tauIso t P).symm

@[simp] theorem shift_zero : L.shift 0 = L := by rw [shift, tauIso_zero]; exact L.reframe_refl

theorem shift_shift (s t : ℝ) : (L.shift s).shift t = L.shift (s + t) := by
  rw [shift, shift, shift, ← reframe_trans, add_comm, tauIso_add]
  rfl

@[simp] theorem shift_neg_shift (t : ℝ) : (L.shift (-t)).shift t = L := by rw [shift_shift]; simp
@[simp] theorem shift_shift_neg (t : ℝ) : (L.shift t).shift (-t) = L := by rw [shift_shift]; simp

def shiftIso (t : ℝ) : LForm P ≃o LForm P := reframeIso (tauIso t P).symm

theorem integral_to_shift (f : Mor P Q) (t : ℝ) :
    L.Integral (M.shift t) f ↔ L.Integral M (f ≫ₐ (tauIso t Q).hom) :=
  integral_to_reframe_iff ..

theorem integral_from_shift (f : Mor P Q) (t : ℝ) :
    (L.shift t).Integral M f ↔ L.Integral M ((tauIso t P).inv ≫ₐ f) :=
  integral_from_reframe_iff ..

@[simp] theorem integral_shift_iff (f : Mor P Q) (t : ℝ) :
    (L.shift t).Integral (M.shift t) f ↔ L.Integral M f := by
  rw [integral_to_shift, integral_from_shift, ← tauIso_nat, IsoA.inv_hom_seq]

@[simp] theorem shift_le_shift_iff (L' : LForm P) (t : ℝ) :
    L.shift t ≤ L'.shift t ↔ L ≤ L' :=
  reframe_le_reframe_iff ..

theorem integral_tau (t : ℝ) : L.Integral L (tau t P) :=
  (L.chart.integral_iff L.chart _).mpr
    ⟨tau t L.model, by rw [gen_tau, tau_nat]⟩

theorem le_shift {t : ℝ} (ht : 0 ≤ t) : L ≤ L.shift t := by
  rw [le_iff, integral_to_shift, Mor.aid_seq, tauIso_hom ht]
  exact L.integral_tau t

theorem shift_mono : Monotone L.shift := by
  intro s t h
  simpa only [shift_shift, add_sub_cancel] using (L.shift s).le_shift (sub_nonneg.mpr h)

theorem shift_restrict {i : Mor P Q} (hi : i.Monic) (t : ℝ) :
    (M.restrict hi).shift t = (M.shift t).restrict hi := by
  symm
  exact (restrict_eq_iff ..).mpr (fun _ _ _ => by
    rw [integral_to_shift, integral_restrict_iff, integral_to_shift, Mor.seq_assoc,
      Mor.seq_assoc, tauIso_nat])

theorem shift_project {p : Mor P Q} (hp : p.Epic) (t : ℝ) :
    (L.project hp).shift t = (L.shift t).project hp := by
  symm
  exact (project_eq_iff ..).mpr (fun _ _ _ => by
    rw [integral_from_shift, integral_project_iff, integral_from_shift,
      ← Mor.seq_assoc, ← tauIso_inv_nat, Mor.seq_assoc])

theorem shift_sum (t : ℝ) : (L.sum M).shift t = (L.shift t).sum (M.shift t) :=
  ((sum_eq_iff ..).mpr ⟨(integral_shift_iff ..).mpr (L.integral_inl M),
    (integral_shift_iff ..).mpr (L.integral_inr M),
    (integral_shift_iff ..).mpr (L.integral_fst M),
    (integral_shift_iff ..).mpr (L.integral_snd M)⟩).symm

theorem shift_reframe (e : IsoA P Q) (t : ℝ) :
    (L.reframe e).shift t = (L.shift t).reframe e := by
  rw [shift, shift, ← reframe_trans, ← reframe_trans]
  exact congrArg L.reframe (IsoA.ext (tauIso_inv_nat t e.hom).symm)

theorem shift_inf (L' : LForm P) (t : ℝ) :
    (L ⊓ L').shift t = L.shift t ⊓ L'.shift t :=
  (shiftIso t).map_inf L L'

theorem shift_sup (L' : LForm P) (t : ℝ) :
    (L ⊔ L').shift t = L.shift t ⊔ L'.shift t :=
  (shiftIso t).map_sup L L'

variable {L M}

def Chart.shift (a : Chart L A) (t : ℝ) : Chart (L.shift t) A :=
  a.reframe (tauIso t P).symm

theorem Integral.shift {f : Mor P Q} (h : L.Integral M f) (t : ℝ) :
    (L.shift t).Integral (M.shift t) f :=
  (integral_shift_iff ..).mpr h

theorem Chart.shift_hom (a : Chart L A) (t : ℝ) :
    (a.shift t).iso.hom = a.iso.hom ≫ₐ (tauIso t P).inv := rfl

theorem Integral.lift_shift (a : Chart L A) (b : Chart M B)
    {f : Mor P Q} (h : L.Integral M f) (t : ℝ) :
    (h.shift t).lift (a.shift t) (b.shift t) = h.lift a b := by
  rw [lift_eq, Chart.shift_hom, Chart.shift_hom, ← Mor.seq_assoc, gen_lift,
    Mor.seq_assoc, Mor.seq_assoc, tauIso_inv_nat]

theorem lift_le_shift (a : Chart L A) {t : ℝ} (ht : 0 ≤ t) :
    ((le_iff ..).mp (L.le_shift ht)).lift a (a.shift t) = tau t A := by
  rw [Integral.lift_eq, Chart.shift_hom, gen_tau, ← Mor.seq_assoc, tau_nat, Mor.seq_assoc,
    ← tauIso_hom ht, IsoA.hom_inv]

end LForm
end OAI.NumberTheory.Langlands
