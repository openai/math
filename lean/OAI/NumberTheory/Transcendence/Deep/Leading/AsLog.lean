module

public import OAI.NumberTheory.Transcendence.Deep.Leading.Extends
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-! # Global common logarithmic forms on cells -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local implicit_reducible] SFT.baseChangeFunctor SnPair.baseChangeFunctor SnPair.openF SnPair.barF
attribute [local instance] Cx.ScalarF.comp'

namespace OAI.NumberTheory.Transcendence.Cell

variable {K : Type} [Field K] {i p : ℤ}

/-- A cell cochain (for global algebraic forms) whose entries
extend as log forms and vanish in form degrees below p. -/
def AsLog (A : Cell (SchFT K)) (p : ℤ) (x : (A.coh (NΓ K)).E i) : Prop :=
  ∀ a j, (A.X a).ExtendsLog (x.val a j) ∧ (j < p → x.val a j = 0)

variable {A B : Cell (SchFT K)} {x y : (A.coh (NΓ K)).E i}

lemma AsLog.mk
    (h : ∀ a j, A.deg a + j = i →
      (A.X a).ExtendsLog (x.val a j) ∧ (j < p → x.val a j = 0)) : A.AsLog p x := by
  intro a j
  by_cases l : A.deg a + j = i
  · exact h a j l
  rw [x.supp _ _ l]
  exact ⟨SFT.extendsLog_zero _ _, fun _ => rfl⟩

lemma asLog_zero (A : Cell (SchFT K)) (p i) :
    A.AsLog p (0 : (A.coh (NΓ K)).E i) :=
  fun _ _ => ⟨SFT.extendsLog_zero _ _, fun _ => rfl⟩

lemma AsLog.mono (h : A.AsLog p x) {q} (l : q ≤ p) : A.AsLog q x :=
  fun a j => ⟨(h a j).1, fun hj => (h a j).2 (hj.trans_le l)⟩

lemma AsLog.add (h : A.AsLog p x) (h' : A.AsLog p y) : A.AsLog p (x + y) :=
  fun a j =>
    ⟨(h a j).1.add (h' a j).1, fun l => by rw [val_add, (h a j).2 l, (h' a j).2 l, add_zero]⟩

lemma AsLog.smul (h : A.AsLog p x) (c : K) : A.AsLog p (c • x) :=
  fun a j => ⟨(h a j).1.smul c, fun l => by rw [val_smul, (h a j).2 l, smul_zero]⟩

lemma AsLog.neg (h : A.AsLog p x) : A.AsLog p (-x) := by simpa using h.smul (-1)

lemma AsLog.sub (h : A.AsLog p x) (h' : A.AsLog p y) : A.AsLog p (x - y) :=
  sub_eq_add_neg x y ▸ h.add h'.neg

lemma asLog_iff_range :
    A.AsLog p x ↔ x ∈ Set.range ((A.cohNat (commonIncl K p)).f i) :=
  ⟨fun h => (A.range_cohNat ..).mpr fun a => (range_commonIncl ..).mpr (h a _),
    by rintro ⟨x, rfl⟩ a j; exact commonIncl_prop p (x.val a j)⟩

lemma asLog_incl (A : Cell (SchFT K)) (p) (x) :
    A.AsLog p ((A.cohNat (commonIncl K p)).f i x) :=
  asLog_iff_range.mpr ⟨x, rfl⟩

lemma AsLog.cycle_lift (h : A.AsLog p x) (hx : (A.coh (NΓ K)).Cycle x) :
    ∃ y, (A.coh (commonΓ K p)).Cycle y ∧ (A.cohNat (commonIncl K p)).f i y = x := by
  obtain ⟨y, rfl⟩ := asLog_iff_range.mp h
  refine ⟨y, ?_, rfl⟩
  apply A.inj_cohNat (commonIncl K p) (fun _ => injective_commonIncl ..)
  rw [map_zero, ← Cx.Hom.comm]
  exact hx

lemma AsLog.d (h : A.AsLog p x) {j} (g : i+1 = j) :
    A.AsLog p ((A.coh (NΓ K)).d g x) := by
  obtain ⟨y, rfl⟩ := asLog_iff_range.mp h
  rw [Cx.Hom.comm]
  exact A.asLog_incl p _

lemma AsLog.pull (h : A.AsLog p x) (f : B ⟶ A) :
    B.AsLog p ((pull (NΓ K) f).f i x) := by
  obtain ⟨y, rfl⟩ := asLog_iff_range.mp h
  exact asLog_iff_range.mpr ⟨(Cell.pull (commonΓ K p) f).f i y,
    congrArg (fun g => g.f i y) (cohNat_naturality (commonIncl K p) f).symm⟩

lemma asLog_single {X : SchFT K} (x) :
    (single X).AsLog p x ↔
      X.ExtendsLog ((cohSingleIso (NΓ K) X).hom.f i x) ∧
      (i < p → (cohSingleIso (NΓ K) X).hom.f i x = 0) := by
  refine ⟨fun h => h () i, fun h => .mk ?_⟩
  rintro ⟨⟩ j e
  have : j = i := by simpa using e
  subst j
  exact h

lemma asLog_single_inv {X : SchFT K} (x) :
    (single X).AsLog p ((cohSingleIso (NΓ K) X).inv.f i x) ↔
      X.ExtendsLog x ∧ (i < p → x = 0) := by
  rw [asLog_single, Cx.iso_inv_hom_apply]

end OAI.NumberTheory.Transcendence.Cell
