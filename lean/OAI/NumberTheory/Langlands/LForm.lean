module

public import OAI.NumberTheory.Langlands.GenericBasic

/-!
# Forms on a generic fiber

`LForm X` (X in `FG C`) describes formal bundles with generic identification
with X, up to integral isomorphism respecting X. Order: the identity of X is
integral.

`L.Integral M f` for generic arrows. `Chart L A` identifies the bundle A
as representing L; `L.chart` an arbitrary choice. The latter helps constructing
operations, but the statements of theorems usually don't refer to it at all.

`LForm.base B` for the identity identification. `LForm.ofIso B e`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B Z : FB C}

/-- Form on a generic fiber. -/
@[ext] structure LForm (P : FG C) where
  accepts (A : FB C) (f : Mor (gen C A) P) : Prop
  rep : ∃ (B : FB C) (e : IsoA (gen C B) P), accepts =
    fun A f => ∃ u : Mor A B, (gen C).map u ≫ₐ e.hom = f

instance : PartialOrder (LForm P) :=
  PartialOrder.lift LForm.accepts fun _ _ => LForm.ext

namespace LForm

/-- Form represented by a formal bundle and a generic identification. -/
def ofIso (B : FB C) (e : IsoA (gen C B) P) : LForm P :=
  ⟨fun A f => ∃ u : Mor A B, (gen C).map u ≫ₐ e.hom = f, B, e, rfl⟩

/-- Base form of a formal bundle. -/
def base (B : FB C) : LForm (gen C B) :=
  ofIso B (IsoA.refl _)

variable (L : LForm P) (M : LForm Q)

/-- A representation of a form on a formal bundle. -/
structure Chart (L : LForm P) (A : FB C) where
  iso : IsoA (gen C A) P
  ok : ofIso A iso = L

def ofIsoChart (A : FB C) (e : IsoA (gen C A) P) : Chart (ofIso A e) A := ⟨e, rfl⟩

def baseChart (A : FB C) : Chart (base A) A := ⟨IsoA.refl _, rfl⟩

def model : FB C := L.rep.choose

def chart : Chart L L.model :=
  ⟨L.rep.choose_spec.choose, LForm.ext L.rep.choose_spec.choose_spec.symm⟩

/-- The generic map is integral between the forms. -/
def Integral (f : Mor P Q) : Prop :=
  ∀ ⦃A g⦄, L.accepts A g → M.accepts A (g ≫ₐ f)

theorem le_iff (L M : LForm P) : L ≤ M ↔ L.Integral M (aid P) := by
  simp only [Integral, Mor.seq_aid]
  exact Iff.rfl

theorem integral_aid : L.Integral L (aid P) := (le_iff _ _).mp le_rfl

variable {L M}

theorem Integral.seq {N : LForm R} {f : Mor P Q} {g : Mor Q R}
    (hf : L.Integral M f) (hg : M.Integral N g) : L.Integral N (f ≫ₐ g) := by
  intro A h w
  rw [← Mor.seq_assoc]
  exact hg (hf w)

theorem Chart.accepts_iff (i : Chart L A) (f : Mor (gen C B) P) :
    L.accepts B f ↔ ∃ u : Mor B A, (gen C).map u ≫ₐ i.iso.hom = f := by
  conv_lhs => rw [← i.ok]
  rfl

theorem Chart.accepts (i : Chart L A) : L.accepts A i.iso.hom :=
  (i.accepts_iff _).mpr ⟨aid A, by simp⟩

theorem accepts_pre {f : Mor (gen C A) P} (hf : L.accepts A f) (u : Mor B A) :
    L.accepts B ((gen C).map u ≫ₐ f) := by
  obtain ⟨v, rfl⟩ := (L.chart.accepts_iff _).mp hf
  exact (L.chart.accepts_iff _).mpr ⟨u ≫ₐ v, by simp⟩

theorem Chart.integral_iff_accepts (i : Chart L A) (f : Mor P Q) :
    L.Integral M f ↔ M.accepts A (i.iso.hom ≫ₐ f) := by
  refine ⟨fun h => h i.accepts, fun h B g hg => ?_⟩
  obtain ⟨u, rfl⟩ := (i.accepts_iff _).mp hg
  rw [Mor.seq_assoc]
  exact accepts_pre h u

theorem Chart.integral_iff (i : Chart L A) (j : Chart M B) (f : Mor P Q) :
    L.Integral M f ↔
      ∃ u : Mor A B, (gen C).map u ≫ₐ j.iso.hom = i.iso.hom ≫ₐ f := by
  rw [i.integral_iff_accepts, j.accepts_iff]

theorem integral_base_left (f : Mor (gen C A) P) :
    (base A).Integral L f ↔ L.accepts A f :=
  ((baseChart A).integral_iff_accepts f).trans
    (show L.accepts A (aid _ ≫ₐ f) ↔ _ from by rw [Mor.aid_seq])

theorem integral_base (f : Mor (gen C A) (gen C B)) :
    (base A).Integral (base B) f ↔ ∃ u, (gen C).map u = f := by
  rw [integral_base_left]
  change (∃ u, (gen C).map u ≫ₐ aid _ = f) ↔ _
  simp

theorem integral_gen (u : Mor A B) : (base A).Integral (base B) ((gen C).map u) :=
  (integral_base _).mpr ⟨u, rfl⟩

theorem Chart.integral_hom (i : Chart L A) : (base A).Integral L i.iso.hom :=
  (integral_base_left _).mpr i.accepts

theorem Chart.integral_inv (i : Chart L A) : L.Integral (base A) i.iso.inv :=
  (i.integral_iff_accepts _).mpr (by
    rw [i.iso.hom_inv, ← integral_base_left]; exact integral_aid _)

theorem Integral.mono {L' : LForm P} {M' : LForm Q} {f : Mor P Q}
    (hf : L.Integral M f) (h : L' ≤ L) (k : M ≤ M') : L'.Integral M' f :=
  fun _ _ hg => k _ _ (hf (h _ _ hg))

theorem integral_zero (L : LForm P) (M : LForm Q) : L.Integral M 0 :=
  (L.chart.integral_iff M.chart _).mpr ⟨0, by simp⟩

theorem Integral.add {f g : Mor P Q} (hf : L.Integral M f) (hg : L.Integral M g) :
    L.Integral M (f + g) := by
  rw [L.chart.integral_iff M.chart] at hf hg ⊢
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  exact ⟨u + v, by rw [AF.map_add, Mor.add_seq, hu, hv, Mor.seq_add]⟩

theorem Integral.neg {f : Mor P Q} (hf : L.Integral M f) : L.Integral M (-f) := by
  rw [L.chart.integral_iff M.chart] at hf ⊢
  obtain ⟨u, hu⟩ := hf
  exact ⟨-u, by rw [AF.map_neg, Mor.neg_seq, hu, Mor.seq_neg]⟩

theorem Integral.sub {f g : Mor P Q} (hf : L.Integral M f) (hg : L.Integral M g) :
    L.Integral M (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

variable {N : LForm R} (i : Chart L A) (j : Chart M B) (k : Chart N Z)

/-- The lift of an integral arrow to charts. -/
def Integral.lift {f : Mor P Q} (hf : L.Integral M f) : Mor A B :=
  ((i.integral_iff j _).mp hf).choose

theorem Integral.gen_lift {f : Mor P Q} (hf : L.Integral M f) :
    (gen C).map (hf.lift i j) ≫ₐ j.iso.hom = i.iso.hom ≫ₐ f :=
  ((i.integral_iff j _).mp hf).choose_spec

theorem Integral.lift_eq {f : Mor P Q} (hf : L.Integral M f) (u : Mor A B) :
    hf.lift i j = u ↔ (gen C).map u ≫ₐ j.iso.hom = i.iso.hom ≫ₐ f :=
  ((gen_faithful.eq_iff).symm.trans j.iso.hom_monic.cancel.symm).trans (by rw [hf.gen_lift, eq_comm])

theorem Integral.lift_seq {f : Mor P Q} {g : Mor Q R}
    (hf : L.Integral M f) (hg : M.Integral N g) :
    (hf.seq hg).lift i k = hf.lift i j ≫ₐ hg.lift j k := by
  rw [Integral.lift_eq, AF.map_seq, Mor.seq_assoc, hg.gen_lift, ← Mor.seq_assoc, hf.gen_lift,
    Mor.seq_assoc]

@[simp] theorem lift_aid :
    (integral_aid L).lift i i = aid A := by rw [Integral.lift_eq]; simp

def Integral.liftIso {e : IsoA P Q} (h : L.Integral M e.hom) (g : M.Integral L e.inv) :
    IsoA A B where
  hom := h.lift i j
  inv := g.lift j i
  hom_inv := by
    rw [← Integral.lift_seq, Integral.lift_eq, e.hom_inv]; simp
  inv_hom := by
    rw [← Integral.lift_seq, Integral.lift_eq, e.inv_hom]; simp

theorem Integral.gen_liftIso_hom {e : IsoA P Q} (h : L.Integral M e.hom) (g : M.Integral L e.inv) :
    (gen C).map (h.liftIso i j g).hom ≫ₐ j.iso.hom = i.iso.hom ≫ₐ e.hom :=
  h.gen_lift i j

def Chart.bridge (i : Chart L A) (j : Chart L B) : IsoA A B :=
  (integral_aid L).liftIso (e := IsoA.refl P) i j (integral_aid L)

theorem Chart.gen_bridge (i : Chart L A) (j : Chart L B) :
    (gen C).map (i.bridge j).hom ≫ₐ j.iso.hom = i.iso.hom :=
  ((integral_aid L).gen_lift i j).trans (Mor.seq_aid _)

theorem Integral.lift_bridge (i' : Chart L Z) {D : FB C} (j' : Chart M D)
    {f : Mor P Q} (hf : L.Integral M f) :
    hf.lift i j ≫ₐ (j.bridge j').hom = (i.bridge i').hom ≫ₐ hf.lift i' j' :=
  gen_faithful (j'.iso.hom_monic.cancel.mp (by
    rw [AF.map_seq, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc,
      j.gen_bridge j', hf.gen_lift, hf.gen_lift, ← Mor.seq_assoc, i.gen_bridge i']))

/-- Change the generic identification. -/
def reframe (L : LForm P) (e : IsoA P Q) : LForm Q :=
  ofIso L.model (L.chart.iso.trans e)

variable (L)

theorem integral_reframe (e : IsoA P Q) : L.Integral (L.reframe e) e.hom :=
  (L.chart.integral_iff_accepts _).mpr (ofIsoChart _ (L.chart.iso.trans e)).accepts

theorem integral_reframe_inv (e : IsoA P Q) : (L.reframe e).Integral L e.inv := by
  change (ofIso L.model (L.chart.iso.trans e)).Integral L e.inv
  rw [(ofIsoChart ..).integral_iff_accepts]
  change L.accepts _ ((L.chart.iso.trans e).hom ≫ₐ e.inv)
  rw [IsoA.trans_hom, Mor.seq_assoc, e.hom_inv, Mor.seq_aid]
  exact L.chart.accepts

variable (M N)

theorem integral_from_reframe_iff (e : IsoA P Q) (f : Mor Q R) :
    (L.reframe e).Integral N f ↔ L.Integral N (e.hom ≫ₐ f) :=
  ⟨(L.integral_reframe e).seq, fun h => by simpa using (L.integral_reframe_inv e).seq h⟩

theorem integral_to_reframe_iff (e : IsoA P Q) (f : Mor R Q) :
    N.Integral (L.reframe e) f ↔ N.Integral L (f ≫ₐ e.inv) :=
  ⟨(·.seq (L.integral_reframe_inv e)), fun h => by simpa using h.seq (L.integral_reframe e)⟩

theorem reframe_le_iff (e : IsoA P Q) :
    L.reframe e ≤ M ↔ L.Integral M e.hom := by
  rw [le_iff, integral_from_reframe_iff, Mor.seq_aid]

theorem le_reframe_iff (e : IsoA P Q) :
    M ≤ L.reframe e ↔ M.Integral L e.inv := by
  rw [le_iff, integral_to_reframe_iff, Mor.aid_seq]

theorem reframe_eq_iff (e : IsoA P Q) :
    L.reframe e = M ↔ L.Integral M e.hom ∧ M.Integral L e.inv := by
  rw [le_antisymm_iff, reframe_le_iff, le_reframe_iff]

@[simp] theorem reframe_refl : L.reframe (IsoA.refl P) = L :=
  (reframe_eq_iff ..).mpr ⟨integral_aid _, integral_aid _⟩

theorem reframe_trans (e : IsoA P Q) (g : IsoA Q R) :
    L.reframe (e.trans g) = (L.reframe e).reframe g :=
  (reframe_eq_iff ..).mpr ⟨(L.integral_reframe e).seq (integral_reframe ..),
    (integral_reframe_inv ..).seq (L.integral_reframe_inv e)⟩

@[simp] theorem reframe_le_reframe_iff (L' : LForm P) (e : IsoA P Q) :
    L.reframe e ≤ L'.reframe e ↔ L ≤ L' := by
  rw [reframe_le_iff, integral_to_reframe_iff, e.hom_inv, ← le_iff]

def reframeIso (e : IsoA P Q) : LForm P ≃o LForm Q where
  toFun L := L.reframe e
  invFun M := M.reframe e.symm
  left_inv L := by simp [← reframe_trans]
  right_inv M := by simp [← reframe_trans]
  map_rel_iff' := fun {_ _} => reframe_le_reframe_iff _ _ e

variable {L}

theorem reframe_base (e : IsoA (gen C A) P) : (base A).reframe e = ofIso A e :=
  (reframe_eq_iff ..).mpr ⟨(ofIsoChart A e).integral_hom, (ofIsoChart A e).integral_inv⟩

theorem reframe_ofIso (e : IsoA (gen C A) P) (g : IsoA P Q) :
    (ofIso A e).reframe g = ofIso A (e.trans g) := by
  rw [← reframe_base, ← reframe_trans, reframe_base]

def Chart.reframe (i : Chart L A) (e : IsoA P Q) : Chart (L.reframe e) A :=
  ⟨i.iso.trans e, by rw [← reframe_ofIso, i.ok]⟩

end LForm
end OAI.NumberTheory.Langlands
