module

public import OAI.NumberTheory.Langlands.LForm.LSub

/-!
# Lattice of forms, direct sum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace LForm

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B Z : FB C}

open bip

variable (L : LForm P) (M : LForm Q)

/-- Characterization of direct sum. -/
structure IsSum (V : LForm (bip P Q)) : Prop where
  inl : L.Integral V inl
  inr : M.Integral V inr
  fst : V.Integral L fst
  snd : V.Integral M snd

theorem isSum_charts (a : L.Chart A) (b : M.Chart B) :
    IsSum L M (ofIso (bip A B) (bip.iso a.iso b.iso)) :=
  let c := ofIsoChart (bip A B) (bip.iso a.iso b.iso)
  ⟨(a.integral_iff c _).mpr ⟨inl, inl_map a.iso.hom b.iso.hom⟩,
   (b.integral_iff c _).mpr ⟨inr, inr_map a.iso.hom b.iso.hom⟩,
   (c.integral_iff a _).mpr ⟨fst, (map_fst a.iso.hom b.iso.hom).symm⟩,
   (c.integral_iff b _).mpr ⟨snd, (map_snd a.iso.hom b.iso.hom).symm⟩⟩

/-- Direct sum of forms. -/
def sum : LForm (bip P Q) :=
  ofIso (bip L.model M.model) (bip.iso L.chart.iso M.chart.iso)

theorem isSum : IsSum L M (L.sum M) := isSum_charts L M L.chart M.chart

theorem integral_inl : L.Integral (L.sum M) inl := (L.isSum M).inl
theorem integral_inr : M.Integral (L.sum M) inr := (L.isSum M).inr
theorem integral_fst : (L.sum M).Integral L fst := (L.isSum M).fst
theorem integral_snd : (L.sum M).Integral M snd := (L.isSum M).snd

theorem integral_to_sum_iff (N : LForm R) (f : Mor R (bip P Q)) :
    N.Integral (L.sum M) f ↔ N.Integral L (f ≫ₐ fst) ∧ N.Integral M (f ≫ₐ snd) := by
  refine ⟨fun h => ⟨h.seq (integral_fst ..), h.seq (integral_snd ..)⟩, fun h => ?_⟩
  rw [← lift_eta f]
  exact (h.1.seq (L.integral_inl M)).add (h.2.seq (L.integral_inr M))

theorem integral_from_sum_iff (N : LForm R) (f : Mor (bip P Q) R) :
    (L.sum M).Integral N f ↔ L.Integral N (inl ≫ₐ f) ∧ M.Integral N (inr ≫ₐ f) := by
  refine ⟨fun h => ⟨(L.integral_inl M).seq h, (L.integral_inr M).seq h⟩, fun h => ?_⟩
  rw [← desc_eta f]
  exact ((L.integral_fst M).seq h.1).add ((L.integral_snd M).seq h.2)

theorem sum_eq_iff (V : LForm (bip P Q)) : L.sum M = V ↔ IsSum L M V := by
  refine ⟨by rintro rfl; exact isSum .., fun h => le_antisymm ?_ ?_⟩
  · rw [le_iff, integral_from_sum_iff, Mor.seq_aid, Mor.seq_aid]; exact ⟨h.inl, h.inr⟩
  · rw [le_iff, integral_to_sum_iff, Mor.aid_seq, Mor.aid_seq]; exact ⟨h.fst, h.snd⟩

@[simp] theorem sum_base (A B : FB C) : (base A).sum (base B) = base (bip A B) :=
  (sum_eq_iff ..).mpr ⟨integral_gen inl, integral_gen inr, integral_gen fst, integral_gen snd⟩

variable {L M}

def Chart.sum (a : L.Chart A) (b : M.Chart B) : (L.sum M).Chart (bip A B) :=
  ⟨bip.iso a.iso b.iso, ((sum_eq_iff ..).mpr (isSum_charts L M a b)).symm⟩

theorem sum_mono {L' : LForm P} {M' : LForm Q}
    (h : L ≤ L') (k : M ≤ M') : L.sum M ≤ L'.sum M' := by
  rw [le_iff, integral_to_sum_iff, Mor.aid_seq, Mor.aid_seq]
  exact ⟨(L.integral_fst M).mono le_rfl h, (L.integral_snd M).mono le_rfl k⟩

theorem short_diag (P : FG C) :
    ShortExactA (lift (aid P) (aid P)) (desc (aid P) (-aid P)) where
  monic := Mor.Monic.of_seq (g := fst) (by rw [lift_fst]; exact (IsoA.refl _).hom_monic)
  epic := Mor.Epic.of_seq (f := inl) (by rw [inl_desc]; exact (IsoA.refl _).hom_epic)
  exact x := by
    rw [← pair_eta x]
    generalize fst.act x = a; generalize snd.act x = b
    simp only [desc_apply, Mor.aid_apply, Mor.neg_apply, ← sub_eq_add_neg, sub_eq_zero,
      lift_apply, fst_pair, snd_pair]
    refine ⟨by rintro rfl; exact ⟨a, rfl⟩, ?_⟩
    rintro ⟨y, h⟩
    exact (by simpa using congrArg fst.act h : y = a).symm.trans
      (by simpa using congrArg snd.act h : y = b)

instance : Min (LForm P) where
  min L M := (L.sum M).restrict (short_diag P).monic

instance : Max (LForm P) where
  max L M := (L.sum M).project (short_diag P).epic

theorem inf_res (L M : LForm P) :
    Res (L ⊓ M) (L.sum M) (lift (aid P) (aid P)) :=
  restrict_res (L.sum M) (short_diag P).monic

theorem sup_proj (L M : LForm P) :
    Proj (L.sum M) (L ⊔ M) (desc (aid P) (-aid P)) :=
  project_proj (L.sum M) (short_diag P).epic

theorem integral_inf_iff (L M : LForm P) (N : LForm Q) (f : Mor Q P) :
    N.Integral (L ⊓ M) f ↔ N.Integral L f ∧ N.Integral M f := by
  rw [inf_res, integral_to_sum_iff]
  simp

theorem integral_sup_iff (L M : LForm P) (N : LForm Q) (f : Mor P Q) :
    (L ⊔ M).Integral N f ↔ L.Integral N f ∧ M.Integral N f := by
  rw [sup_proj, integral_from_sum_iff]
  simp
  exact fun _ => ⟨fun h => by simpa using h.neg, Integral.neg⟩

theorem le_inf_iff' (L M K : LForm P) : K ≤ L ⊓ M ↔ K ≤ L ∧ K ≤ M := by
  simp only [le_iff, integral_inf_iff]

theorem sup_le_iff' (L M K : LForm P) : L ⊔ M ≤ K ↔ L ≤ K ∧ M ≤ K := by
  simp only [le_iff, integral_sup_iff]

instance : Lattice (LForm P) where
  inf := min
  sup := max
  inf_le_left L M := ((le_inf_iff' L M _).mp le_rfl).1
  inf_le_right L M := ((le_inf_iff' L M _).mp le_rfl).2
  le_inf _ _ _ h k := (le_inf_iff' ..).mpr ⟨h, k⟩
  le_sup_left L M := ((sup_le_iff' L M _).mp le_rfl).1
  le_sup_right L M := ((sup_le_iff' L M _).mp le_rfl).2
  sup_le _ _ _ h k := (sup_le_iff' ..).mpr ⟨h, k⟩

theorem restrict_inf (L M : LForm Q) {i : Mor P Q} (hi : i.Monic) :
    (L ⊓ M).restrict hi = L.restrict hi ⊓ M.restrict hi := by
  apply eq_of_forall_le_iff
  intro K
  rw [le_restrict_iff, integral_inf_iff, le_inf_iff', le_restrict_iff, le_restrict_iff]

theorem project_sup (L M : LForm P) {p : Mor P Q} (hp : p.Epic) :
    (L ⊔ M).project hp = L.project hp ⊔ M.project hp := by
  apply eq_of_forall_ge_iff
  intro K
  rw [project_le_iff, integral_sup_iff, sup_le_iff', project_le_iff, project_le_iff]

end LForm
end OAI.NumberTheory.Langlands
