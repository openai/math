module

public import OAI.NumberTheory.Langlands.LForm
import OAI.NumberTheory.Langlands.AFExact

/-!
# Restriction and projection of forms

These operations have an integrality universal property and correspond
exactly to strict maps on charts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace LForm

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B Z : FB C}
variable {L : LForm P} {M : LForm Q}

def Res (L : LForm P) (M : LForm Q) (i : Mor P Q) : Prop :=
  ∀ ⦃R : FG C⦄ (N : LForm R) (f : Mor R P),
    N.Integral L f ↔ N.Integral M (f ≫ₐ i)

theorem res_of_strictMono (a : L.Chart A) (b : M.Chart B)
    (i : Mor P Q) {u : Mor A B} (hu : u.StrictMono)
    (w : (gen C).map u ≫ₐ b.iso.hom = a.iso.hom ≫ₐ i) :
    Res L M i := by
  have h : L.Integral M i := (a.integral_iff b i).mpr ⟨_, w⟩
  intro R N f
  refine ⟨(·.seq h), fun k => (N.chart.integral_iff a f).mpr ?_⟩
  obtain ⟨v, hv⟩ := (N.chart.integral_iff b _).mp k
  let g := N.chart.iso.hom ≫ₐ f ≫ₐ a.iso.inv
  have k : (gen C).map v = g ≫ₐ (gen C).map u :=
    b.iso.hom_monic.cancel.mp (by simp [g, hv, w])
  obtain ⟨z, rfl⟩ := (hu.gen_range_factor v).mp (by rw [k]; exact Mor.range_seq_le ..)
  rw [AF.map_seq] at k
  exact ⟨z, by rw [hu.gen.cancel.mp k]; simp [g]⟩

theorem Res.integral {i : Mor P Q} (h : Res L M i) : L.Integral M i := by
  simpa using (h L _).mp (integral_aid L)

theorem Res.le {i : Mor P Q} (h : Res L M i)
    {L' : LForm P} (h' : L'.Integral M i) : L' ≤ L := by
  rw [le_iff, h, Mor.aid_seq]
  exact h'

theorem exists_res (M : LForm Q) {i : Mor P Q} (hi : i.Monic) :
    ∃ L, Res L M i := by
  obtain ⟨A, u, e, hu, w⟩ := gen_lift_monic (hi.seq M.chart.iso.inv_monic)
  exact ⟨_, res_of_strictMono (ofIsoChart A e) M.chart i hu (by rw [← w]; simp [ofIsoChart])⟩

/-- Induced form on a subobject. -/
def restrict (M : LForm Q) {i : Mor P Q} (hi : i.Monic) : LForm P :=
  (exists_res M hi).choose

variable {i : Mor P Q}

theorem restrict_res (M : LForm Q) (hi : i.Monic) : Res (M.restrict hi) M i :=
  (exists_res M hi).choose_spec

theorem integral_restrict_iff (M : LForm Q) (hi : i.Monic) (N : LForm R) (f : Mor R P) :
    N.Integral (M.restrict hi) f ↔ N.Integral M (f ≫ₐ i) :=
  M.restrict_res hi _ _

theorem restrict_integral (M : LForm Q) (hi : i.Monic) : (M.restrict hi).Integral M i :=
  (M.restrict_res hi).integral

theorem Res.unique {L' : LForm P} (h : Res L M i) (h' : Res L' M i) :
    L = L' :=
  le_antisymm (h'.le h.integral) (h.le h'.integral)

theorem restrict_eq_iff (L : LForm P) (M : LForm Q) (hi : i.Monic) :
    M.restrict hi = L ↔ Res L M i :=
  ⟨by rintro rfl; exact restrict_res M hi, (restrict_res M hi).unique⟩

theorem le_restrict_iff (L : LForm P) (M : LForm Q) (hi : i.Monic) :
    L ≤ M.restrict hi ↔ L.Integral M i := by
  rw [le_iff, integral_restrict_iff, Mor.aid_seq]

theorem restrict_mono (hi : i.Monic) :
    Monotone (fun M => restrict M hi) :=
  fun M M' k => (le_restrict_iff _ M' hi).mpr ((M.restrict_integral hi).mono le_rfl k)

theorem restrict_seq {j : Mor Q R} (N : LForm R) (hi : i.Monic) (hj : j.Monic) :
    N.restrict (hi.seq hj) = (N.restrict hj).restrict hi :=
  (restrict_eq_iff ..).mpr (fun _ _ _ => by
    rw [integral_restrict_iff, integral_restrict_iff, Mor.seq_assoc])

theorem Res.strictMono (h : Res L M i) (hi : i.Monic) (a : L.Chart A) (b : M.Chart B) :
    (h.integral.lift a b).StrictMono := by
  obtain ⟨Z, u, e, hu, w⟩ := gen_lift_monic (hi.seq b.iso.inv_monic)
  have k : (gen C).map u ≫ₐ b.iso.hom = e.hom ≫ₐ i := by rw [← w]; simp
  let z : L.Chart Z :=
    ⟨e, (res_of_strictMono (ofIsoChart Z e) b i hu k).unique h⟩
  have k' : (gen C).map u ≫ₐ b.iso.hom = z.iso.hom ≫ₐ i := k
  have v : h.integral.lift a b = (a.bridge z).hom ≫ₐ u := by
    rw [Integral.lift_eq, AF.map_seq, Mor.seq_assoc, k', ← Mor.seq_assoc, a.gen_bridge]
  rw [v]
  exact (a.bridge z).hom_isIso.strictMono.seq hu

theorem restrict_base {i : Mor A B} (hi : i.StrictMono) :
    (base B).restrict hi.gen = base A :=
  (restrict_eq_iff ..).mpr (res_of_strictMono (baseChart A) (baseChart B) _ hi (by
    change _ ≫ₐ aid _ = aid _ ≫ₐ _
    rw [Mor.aid_seq, Mor.seq_aid]))

def Proj (L : LForm P) (M : LForm Q) (p : Mor P Q) : Prop :=
  ∀ ⦃R : FG C⦄ (N : LForm R) (f : Mor Q R),
    M.Integral N f ↔ L.Integral N (p ≫ₐ f)

theorem proj_of_strictEpi (a : L.Chart A) (b : M.Chart B)
    (p : Mor P Q) {u : Mor A B} (hu : u.StrictEpi)
    (w : (gen C).map u ≫ₐ b.iso.hom = a.iso.hom ≫ₐ p) :
    Proj L M p := by
  have h : L.Integral M p := (a.integral_iff b p).mpr ⟨_, w⟩
  intro R N f
  refine ⟨h.seq, fun k => (b.integral_iff N.chart f).mpr ?_⟩
  obtain ⟨v, hv⟩ := (a.integral_iff N.chart _).mp k
  let g := b.iso.hom ≫ₐ f ≫ₐ N.chart.iso.inv
  have k : (gen C).map v = (gen C).map u ≫ₐ g :=
    N.chart.iso.hom_monic.cancel.mp (by
      simp only [g, hv, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
      rw [← Mor.seq_assoc ((gen C).map u), w, Mor.seq_assoc])
  obtain ⟨z, rfl⟩ := (hu.gen_ker_factor v).mp (by rw [k]; exact Mor.ker_le_seq ..)
  rw [AF.map_seq] at k
  exact ⟨z, by rw [hu.gen.cancel.mp k]; simp [g]⟩

variable {p : Mor P Q}

theorem Proj.integral (h : Proj L M p) : L.Integral M p := by
  simpa using (h M _).mp (integral_aid M)

theorem Proj.le (h : Proj L M p)
    {M' : LForm Q} (h' : L.Integral M' p) : M ≤ M' := by
  rw [le_iff, h, Mor.seq_aid]
  exact h'

theorem exists_proj (L : LForm P) (hp : p.Epic) :
    ∃ M, Proj L M p := by
  obtain ⟨B, u, e, hu, w⟩ := gen_lift_epic (L.chart.iso.hom_epic.seq hp)
  exact ⟨_, proj_of_strictEpi L.chart (ofIsoChart B e) p hu w⟩

/-- Induced form on a quotient. -/
def project (L : LForm P) (hp : p.Epic) : LForm Q :=
  (exists_proj L hp).choose

theorem project_proj (L : LForm P) (hp : p.Epic) : Proj L (L.project hp) p :=
  (exists_proj L hp).choose_spec

theorem integral_project_iff (L : LForm P) (hp : p.Epic) (N : LForm R) (f : Mor Q R) :
    (L.project hp).Integral N f ↔ L.Integral N (p ≫ₐ f) :=
  L.project_proj hp _ _

theorem project_integral (L : LForm P) (hp : p.Epic) : L.Integral (L.project hp) p :=
  (L.project_proj hp).integral

theorem Proj.unique {M' : LForm Q} (h : Proj L M p) (h' : Proj L M' p) :
    M = M' :=
  le_antisymm (h.le h'.integral) (h'.le h.integral)

theorem project_eq_iff (L : LForm P) (M : LForm Q) (hp : p.Epic) :
    L.project hp = M ↔ Proj L M p :=
  ⟨by rintro rfl; exact project_proj L hp, (project_proj L hp).unique⟩

theorem project_le_iff (L : LForm P) (M : LForm Q) (hp : p.Epic) :
    L.project hp ≤ M ↔ L.Integral M p := by
  rw [le_iff, integral_project_iff, Mor.seq_aid]

theorem project_mono (hp : p.Epic) :
    Monotone (fun L => project L hp) :=
  fun L L' k => (project_le_iff L _ hp).mpr ((L'.project_integral hp).mono k le_rfl)

theorem project_seq {q : Mor Q R} (L : LForm P) (hp : p.Epic) (hq : q.Epic) :
    L.project (hp.seq hq) = (L.project hp).project hq :=
  (project_eq_iff ..).mpr (fun _ _ _ => by
    rw [integral_project_iff, integral_project_iff, Mor.seq_assoc])

theorem Proj.strictEpi (h : Proj L M p) (hp : p.Epic) (a : L.Chart A) (b : M.Chart B) :
    (h.integral.lift a b).StrictEpi := by
  obtain ⟨Z, u, e, hu, w⟩ := gen_lift_epic (a.iso.hom_epic.seq hp)
  let z : M.Chart Z :=
    ⟨e, (proj_of_strictEpi a (ofIsoChart Z e) p hu w).unique h⟩
  have v : h.integral.lift a b = u ≫ₐ (z.bridge b).hom := by
    rw [Integral.lift_eq, AF.map_seq, Mor.seq_assoc, z.gen_bridge]
    exact w
  rw [v]
  exact hu.seq (z.bridge b).hom_isIso.strictEpi

theorem project_base {p : Mor A B} (hp : p.StrictEpi) :
    (base A).project hp.gen = base B :=
  (project_eq_iff ..).mpr (proj_of_strictEpi (baseChart A) (baseChart B) _ hp (by
    change _ ≫ₐ aid _ = aid _ ≫ₐ _
    rw [Mor.aid_seq, Mor.seq_aid]))

theorem Integral.gen_lift_inv (h : L.Integral M i) (a : L.Chart A) (b : M.Chart B) :
    i ≫ₐ b.iso.inv = a.iso.inv ≫ₐ (gen C).map (h.lift a b) := by
  rw [b.iso.seq_hom_eq_iff.mp (h.gen_lift a b)]
  simp

theorem lift_short {N : LForm R} {q : Mor Q R} (h : ShortExactA i q)
    (hi : Res L M i) (hq : Proj M N q) (a : L.Chart A) (b : M.Chart B) (c : N.Chart Z) :
    StrictShort (hi.integral.lift a b) (hq.integral.lift b c) :=
  strictShort_of_gen (hi.strictMono h.monic a b) (hq.strictEpi h.epic b c) <|
    h.exact.of_iso a.iso.symm b.iso.symm c.iso.symm (hi.integral.gen_lift_inv a b)
      (hq.integral.gen_lift_inv b c)

end LForm
end OAI.NumberTheory.Langlands
