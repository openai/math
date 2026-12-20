module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.CoefficientMaps
import Mathlib.Tactic.LinearCombination

/-!
# Framed relative cohomology

Degree one: cocycles with local primitives, not mod coboundaries.
Degree two: mapping-fiber cohomology.
Empty family recovers (Z¹,H²). Coefficient sequence starts in degree one.

-/

@[expose] public noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate

-- API in topological groups; we routinely include these hypotheses.

/-- A localization. -/
structure Spot (G : Type) [Group G] [TopologicalSpace G] where
  src : Type
  [group : Group src]
  [top : TopologicalSpace src]
  [topGroup : IsTopologicalGroup src]
  hom : src →* G
  cont : Continuous hom

attribute [instance] Spot.group Spot.top Spot.topGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] [IsTopologicalAddGroup P]
    {ρ : Action G M} {σ : Action G N} {τ : Action G P}

namespace Spot
variable (v : Spot G)

abbrev loc (ρ : Action G M) := ρ.comp v.hom v.cont

abbrev arr (f : Arrow ρ σ) : Arrow (v.loc ρ) (v.loc σ) :=
  f.restrict _ _

abbrev z1 : Z1 ρ →+ Z1 (v.loc ρ) := Z1.comp ..
abbrev h1 : H1 ρ →+ H1 (v.loc ρ) := H1.comp ..
abbrev z2 : Z2 ρ →+ Z2 (v.loc ρ) := Z2.comp ..
abbrev h2 : H2 ρ →+ H2 (v.loc ρ) := H2.comp ..
abbrev c1 : C(G, M) →+ C(v.src, M) := preC M v.hom v.cont

end Spot

variable {ι : Type} (s : ι → Spot G)

def frameGroup (ρ : Action G M) : AddSubgroup (Z1 ρ × (ι → M)) where
  carrier := {x | ∀ i, (s i).z1 x.1 = ((s i).loc ρ).d (x.2 i)}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i; simp [hx i, hy i]
  neg_mem' := by intro x hx i; simp [hx i]

abbrev R1 (ρ : Action G M) : Type := frameGroup s ρ

def relGroup (ρ : Action G M) : AddSubgroup (Z2 ρ × (∀ i, C((s i).src, M))) where
  carrier := {x | ∀ i, (s i).z2 x.1 = ((s i).loc ρ).d2 (x.2 i)}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i; simp [hx i, hy i]
  neg_mem' := by intro x hx i; simp [hx i]

abbrev Y2 (ρ : Action G M) : Type := relGroup s ρ

/-- Relative differential (signs chosen for readability of frames). -/
def relD (ρ : Action G M) : C(G, M) × (ι → M) →+ Y2 s ρ where
  toFun x := ⟨⟨ρ.d2 x.1, fun i =>
    (s i).c1 x.1 - (((s i).loc ρ).d (x.2 i)).toC⟩, by intro i; simp⟩
  map_zero' := by apply Subtype.ext; simp; rfl
  map_add' x y := by apply Subtype.ext; simp [funext_iff, sub_add_sub_comm]

@[simp] lemma relD_val (x : C(G, M) × (ι → M)) :
    (relD s ρ x).val = (ρ.d2 x.1, fun i => (s i).c1 x.1 - (((s i).loc ρ).d (x.2 i)).toC) :=
  rfl

abbrev R2 (ρ : Action G M) := Y2 s ρ ⧸ (relD s ρ).range

def R2.mk (ρ : Action G M) : Y2 s ρ →+ R2 s ρ := QuotientAddGroup.mk' _

def R1.toC (ρ : Action G M) : R1 s ρ →+ C(G, M) × (ι → M) where
  toFun x := (x.val.1.toC, x.val.2)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma R1.toC_apply (x : R1 s ρ) :
    R1.toC s ρ x = (x.val.1.toC, x.val.2) := rfl

def relRow (ρ : Action G M) : Row (R1 s ρ) (C(G, M) × (ι → M)) (Y2 s ρ) (R2 s ρ) where
  i := R1.toC s ρ
  d := relD s ρ
  p := R2.mk s ρ
  inj := fun _ _ h => Subtype.ext (Prod.ext (Z1.toC_injective (congrArg Prod.fst h))
    ((congrArg (Prod.snd (α := C(G,M))) h)))
  left := by
    rintro ⟨x,y⟩
    simp only [Subtype.ext_iff, relD_val, AddSubgroup.coe_zero, Prod.mk_eq_zero, funext_iff,
      Pi.zero_apply, sub_eq_zero]
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨z,rfl⟩ := (ρ.d2_eq_zero x).mp hx
      exact ⟨⟨(z,y), fun i => Z1.toC_injective (hy i)⟩,rfl⟩
    · rintro ⟨⟨⟨z,b⟩,h⟩,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨Z1.d2_toC z, fun i => congrArg Z1.toC (h i)⟩
  right x := QuotientAddGroup.eq_zero_iff _
  surj := QuotientAddGroup.mk'_surjective _

namespace Arrow
variable (f : Arrow ρ σ)

def r1 : R1 s ρ →+ R1 s σ where
  toFun x := ⟨(f.z1 x.val.1, fun i => f (x.val.2 i)), fun i => by
    have e := congrArg ((s i).arr f).z1 (x.property i)
    rw [z1_d] at e
    exact e⟩
  map_zero' := by apply Subtype.ext; simp; rfl
  map_add' _ _ := by apply Subtype.ext; simp; rfl

def y2 : Y2 s ρ →+ Y2 s σ where
  toFun x := ⟨(f.z2 x.val.1, fun i => ((s i).arr f).c1 (x.val.2 i)), fun i => by
    have e := congrArg ((s i).arr f).z2 (x.property i)
    rw [z2_d] at e
    exact e⟩
  map_zero' := by apply Subtype.ext; simp; rfl
  map_add' _ _ := by apply Subtype.ext; simp; rfl

omit [IsTopologicalGroup G] in
@[simp] lemma r1_val (x : R1 s ρ) :
    (f.r1 s x).val = (f.z1 x.val.1, fun i => f (x.val.2 i)) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma y2_val (x : Y2 s ρ) :
    (f.y2 s x).val = (f.z2 x.val.1, fun i => ((s i).arr f).c1 (x.val.2 i)) := rfl

def rc (ι : Type) : C(G, M) × (ι → M) →+ C(G, N) × (ι → N) where
  toFun x := (f.c1 x.1, fun i => f (x.2 i))
  map_zero' := by simp; rfl
  map_add' _ _ := by simp; rfl

omit [IsTopologicalGroup G] in
@[simp] lemma rc_apply (x : C(G, M) × (ι → M)) :
    f.rc ι x = (f.c1 x.1, fun i => f (x.2 i)) := rfl

lemma y2_relD (x : C(G, M) × (ι → M)) :
    f.y2 s (relD s ρ x) = relD s σ (f.rc ι x) := by
  apply Subtype.ext
  simp
  rfl

def r2 : R2 s ρ →+ R2 s σ :=
  QuotientAddGroup.map _ _ (f.y2 s) <| by
    rintro _ ⟨b,rfl⟩
    exact ⟨_, (f.y2_relD s b).symm⟩

@[simp] lemma r2_mk (x : Y2 s ρ) :
    f.r2 s (R2.mk s ρ x) = R2.mk s σ (f.y2 s x) := rfl

def relMap : Row.Map (relRow s ρ) (relRow s σ) where
  k := f.r1 s
  m := f.rc ι
  n := f.y2 s
  c := f.r2 s
  i _ := rfl
  d := f.y2_relD s
  p _ := rfl

end Arrow

variable {s}

@[elab_as_elim] lemma R2.induction {P : R2 s ρ → Prop} (x : R2 s ρ)
    (mk : ∀ y, P (R2.mk s ρ y)) : P x := by
  obtain ⟨_,rfl⟩ := (relRow s ρ).surj x
  exact mk _

variable (s)
open Topology

namespace Arrow
variable (f : Arrow ρ σ)

omit [IsTopologicalGroup G] in
@[simp] lemma r1_id (x : R1 s ρ) : (id ρ).r1 s x = x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma r1_comp (g : Arrow σ τ) (x : R1 s ρ) :
    (g.comp f).r1 s x = g.r1 s (f.r1 s x) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma r1_zero (x : R1 s ρ) : (0 : Arrow ρ σ).r1 s x = 0 := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma r1_add (g : Arrow ρ σ) (x : R1 s ρ) :
    (f + g).r1 s x = f.r1 s x + g.r1 s x := rfl

omit [IsTopologicalGroup G] in
lemma r1_leftInv {g : Arrow σ ρ} (h : g.comp f = id ρ) :
    LeftInverse (g.r1 s) (f.r1 s) := fun x => by rw [← r1_comp, h, r1_id]

omit [IsTopologicalGroup G] in
@[simp] lemma y2_id (x : Y2 s ρ) : (id ρ).y2 s x = x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma y2_comp (g : Arrow σ τ) (x : Y2 s ρ) :
    (g.comp f).y2 s x = g.y2 s (f.y2 s x) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma y2_zero (x : Y2 s ρ) : (0 : Arrow ρ σ).y2 s x = 0 := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma y2_add (g : Arrow ρ σ) (x : Y2 s ρ) :
    (f + g).y2 s x = f.y2 s x + g.y2 s x := rfl

omit [IsTopologicalGroup G] in
lemma y2_leftInv {g : Arrow σ ρ} (h : g.comp f = id ρ) :
    LeftInverse (g.y2 s) (f.y2 s) := fun x => by rw [← y2_comp, h, y2_id]

@[simp] lemma r2_id (x : R2 s ρ) : (id ρ).r2 s x = x := by
  induction x using R2.induction; rfl

@[simp] lemma r2_comp (g : Arrow σ τ) (x : R2 s ρ) :
    (g.comp f).r2 s x = g.r2 s (f.r2 s x) := by
  induction x using R2.induction; rfl

@[simp] lemma r2_zero (x : R2 s ρ) : (0 : Arrow ρ σ).r2 s x = 0 := by
  induction x using R2.induction; simp

@[simp] lemma r2_add (g : Arrow ρ σ) (x : R2 s ρ) :
    (f + g).r2 s x = f.r2 s x + g.r2 s x := by
  induction x using R2.induction; simp

lemma r2_leftInv {g : Arrow σ ρ} (h : g.comp f = id ρ) :
    LeftInverse (g.r2 s) (f.r2 s) := fun x => by rw [← r2_comp, h, r2_id]

omit [IsTopologicalGroup G] in
lemma r1_bij (he : IsEmbedding f) (hs : Surjective f) :
    Bijective (f.r1 s) := by
  obtain ⟨g,h,k⟩ := f.bij_split he hs
  exact ⟨(f.r1_leftInv s h).injective, fun y => ⟨_, g.r1_leftInv s k y⟩⟩

lemma r2_bij (he : IsEmbedding f) (hs : Surjective f) :
    Bijective (f.r2 s) := by
  obtain ⟨g,h,k⟩ := f.bij_split he hs
  exact ⟨(f.r2_leftInv s h).injective, fun y => ⟨_, g.r2_leftInv s k y⟩⟩

end Arrow

variable {f : Arrow ρ σ} {g : Arrow σ τ}

lemma Short.snakeRel (h : Short f g) : Row.Snake (f.relMap s) (g.relMap s) where
  mi := by
    intro x y e
    change f.rc _ _ = f.rc _ _ at e
    simp only [Arrow.rc_apply, Prod.mk.injEq, funext_iff] at e
    exact Prod.ext (f.c1_inj h.inj e.1) (funext fun i => h.inj (e.2 i))
  me := by
    change Exact (f.rc ι) (g.rc ι)
    intro x
    constructor
    · simp only [Arrow.rc_apply, Prod.mk_eq_zero, funext_iff, Pi.zero_apply]
      rintro ⟨hx,hy⟩
      obtain ⟨a,ha⟩ := (h.c1 _).mp hx
      choose b hb using fun i => (h.ex _).mp (hy i)
      exact ⟨(a,b), Prod.ext ha (funext hb)⟩
    · rintro ⟨_,rfl⟩
      exact Prod.ext (h.c1.apply_apply_eq_zero _) (funext fun i => h.ex.apply_apply_eq_zero _)
  ms := by
    intro x
    obtain ⟨a,ha⟩ := h.c1_surj x.1
    choose b hb using fun i => h.surj (x.2 i)
    exact ⟨(a,b), Prod.ext ha (funext hb)⟩
  ni := by
    intro x y e
    change f.y2 s x = f.y2 s y at e
    simp only [Subtype.ext_iff, Arrow.y2_val, Prod.mk.injEq, funext_iff] at e
    exact Subtype.ext (Prod.ext (f.z2_inj h.inj e.1)
      (funext fun i => ((s i).arr f).c1_inj h.inj (e.2 i)))

  ne := by
    change Exact (f.y2 s) (g.y2 s)
    intro x
    constructor
    · simp only [Subtype.ext_iff, Arrow.y2_val, AddSubgroup.coe_zero, Prod.mk_eq_zero,
        funext_iff, Pi.zero_apply]
      rintro ⟨hx,hy⟩
      obtain ⟨a,ha⟩ := (h.z2 _).mp hx
      choose b hb using fun i => ((h.restrict _ _).c1 _).mp (hy i)
      refine ⟨⟨(a,b), ?_⟩, Subtype.ext (Prod.ext ha (funext hb))⟩
      intro i
      apply ((s i).arr f).z2_inj h.inj
      change (s i).z2 (f.z2 a) = (f.restrict _ _).z2 (Action.d2 _ (b i))
      rw [Arrow.z2_d, ha, hb]
      exact x.property i
    · rintro ⟨_,rfl⟩
      rw [← Arrow.y2_comp, h.zero, Arrow.y2_zero]

def Short.rel (h : Short f g) : Six (f.r1 s) (g.r1 s) (f.r2 s) (g.r2 s) :=
  (h.snakeRel s).six

/-! ## Relation to absolute groups -/

namespace Rel
variable (ρ)

def frame : (∀ i, ((s i).loc ρ).invs) →+ R1 s ρ where
  toFun b := ⟨(0, fun i => b i), fun i => by
    show (s i).z1 0 = _
    rw [map_zero]
    exact (b i).property.symm⟩
  map_zero' := rfl
  map_add' _ _ := by apply Subtype.ext; simp; rfl

def fst : R1 s ρ →+ Z1 ρ where
  toFun x := x.val.1
  map_zero' := rfl
  map_add' _ _ := rfl

def res : Z1 ρ →+ ∀ i, H1 ((s i).loc ρ) where
  toFun z i := ((s i).z1 z).cls
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def frameTwo : (∀ i, Z1 ((s i).loc ρ)) →+ Y2 s ρ where
  toFun b := ⟨(0, fun i => (b i).toC), by intro i; simp⟩
  map_zero' := rfl
  map_add' _ _ := by apply Subtype.ext; simp; rfl

def localMk : (∀ i, Z1 ((s i).loc ρ)) →+ ∀ i, H1 ((s i).loc ρ) where
  toFun z i := (z i).cls
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

omit [IsTopologicalGroup G] in
lemma localMk_surj : Surjective (localMk ρ s) := by
  intro x
  choose y hy using fun i => H1.surjective _ (x i)
  exact ⟨y, funext hy⟩

lemma mk_zero (x : Y2 s ρ) :
    R2.mk s ρ x = 0 ↔ ∃ c, relD s ρ c = x :=
  QuotientAddGroup.eq_zero_iff _

def connect : (∀ i, H1 ((s i).loc ρ)) →+ R2 s ρ :=
  (localMk ρ s).liftOfRightInverse _ (rightInverse_surjInv (localMk_surj ρ s))
    ⟨(R2.mk s ρ).comp (frameTwo ρ s), by
      intro x hx
      change localMk ρ s x = 0 at hx
      choose b hb using fun i => ((x i).cls_eq_zero).mp (congr_fun hx i)
      refine (mk_zero ..).mpr ⟨(0,-b), Subtype.ext ?_⟩
      rw [relD_val]
      exact Prod.ext (map_zero (ρ.d2)) (funext fun i => by
        dsimp [frameTwo]; simp [hb]; rfl)⟩

lemma connect_mk (x : ∀ i, Z1 ((s i).loc ρ)) :
    connect ρ s (localMk ρ s x) = R2.mk s ρ (frameTwo ρ s x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

def abs : R2 s ρ →+ H2 ρ :=
  let a : Y2 s ρ →+ Z2 ρ :=
    { toFun := fun x => x.val.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  QuotientAddGroup.lift _ ((H2.mk _).comp a) (by
    rintro _ ⟨b,rfl⟩
    exact Z2.cls_d b.1)

lemma abs_mk (x : Y2 s ρ) :
    Rel.abs ρ s (R2.mk s ρ x) = x.val.1.cls := rfl

def resTwo : H2 ρ →+ ∀ i, H2 ((s i).loc ρ) where
  toFun x i := (s i).h2 x
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

omit [IsTopologicalGroup G] in
lemma inj : Injective (frame ρ s) := fun _ _ h => funext fun i =>
  Subtype.ext (congrArg (fun x : R1 s ρ => x.val.2 i) h)

omit [IsTopologicalGroup G] in
lemma exact₁ : Exact (frame ρ s) (fst ρ s) := by
  rintro ⟨⟨x,b⟩,h⟩
  constructor
  · rintro (rfl : x = 0)
    exact ⟨fun i => ⟨b i, (h i).symm.trans (map_zero _)⟩, rfl⟩
  · rintro ⟨y,e⟩
    rw [← e]; rfl

omit [IsTopologicalGroup G] in
lemma exact₂ : Exact (fst ρ s) (res ρ s) := by
  intro x
  constructor
  · intro h
    choose b hb using fun i => (((s i).z1 x).cls_eq_zero).mp (congr_fun h i)
    exact ⟨⟨(x,b), fun i => (hb i).symm⟩, rfl⟩
  · rintro ⟨y,rfl⟩
    exact funext fun i => (Z1.cls_eq_zero _).mpr ⟨_, (y.property i).symm⟩

lemma exact₃ : Exact (res ρ s) (connect ρ s) := by
  intro x
  constructor
  · obtain ⟨y,rfl⟩ := localMk_surj ρ s x
    rw [connect_mk, mk_zero]
    rintro ⟨⟨a,b⟩,e⟩
    obtain ⟨z,rfl⟩ := (ρ.d2_eq_zero a).mp (congrArg (fun x => x.val.1) e)
    refine ⟨z, funext fun i => ?_⟩
    have h : (s i).z1 z - ((s i).loc ρ).d (b i) = y i :=
      Z1.toC_injective (congrArg (fun x : Y2 s ρ => x.val.2 i) e)
    change ((s i).z1 z).cls = (y i).cls
    simp [← h]
  · rintro ⟨z,rfl⟩
    change connect ρ s (localMk ρ s (fun i => (s i).z1 z)) = 0
    rw [connect_mk, mk_zero]
    exact ⟨(z.toC,0), Subtype.ext (by simp [frameTwo]; rfl)⟩

lemma exact₄ : Exact (connect ρ s) (Rel.abs ρ s) := by
  intro x
  constructor
  · induction x using R2.induction with
    | mk y =>
      rw [abs_mk, Z2.cls_eq_zero]
      rintro ⟨a,e⟩
      let y' := y - relD s ρ (a,0)
      have h : y'.val.1 = 0 := sub_eq_zero.mpr e.symm
      choose b hb using fun i => (((s i).loc ρ).d2_eq_zero (y'.val.2 i)).mp
        (by rw [← y'.property i, h, map_zero])

      refine ⟨localMk ρ s b, ?_⟩
      have e' : frameTwo ρ s b = y' := Subtype.ext (Prod.ext h.symm (funext hb))
      rw [connect_mk, e']
      unfold y'
      rw [map_sub, (mk_zero ..).mpr ⟨_,rfl⟩, sub_zero]
  · rintro ⟨y,rfl⟩
    obtain ⟨_,rfl⟩ := localMk_surj ρ s y
    rw [connect_mk, abs_mk]
    exact Z2.cls_zero

lemma exact₅ : Exact (Rel.abs ρ s) (resTwo ρ s) := by
  intro x
  constructor
  · induction x using H2.induction with
    | cls x =>
      intro h
      choose b hb using fun i => ((s i).z2 x).cls_eq_zero.mp (congr_fun h i)
      exact ⟨R2.mk s ρ ⟨(x,b), fun i => (hb i).symm⟩, rfl⟩
  · rintro ⟨y,rfl⟩
    induction y using R2.induction with
    | mk y =>
      exact funext fun i => ((s i).z2 _).cls_eq_zero.mpr ⟨_,(y.property i).symm⟩

variable {ρ}

lemma abs_r2 (f : Arrow ρ σ) (x : R2 s ρ) :
    Rel.abs σ s (f.r2 s x) = f.h2 (Rel.abs ρ s x) := by
  induction x using R2.induction
  rfl

variable (ρ)

lemma abs_inj [∀ i, Subsingleton (H1 ((s i).loc ρ))] :
    Injective (Rel.abs ρ s) := by
  rw [injective_iff_map_eq_zero]
  intro x h
  obtain ⟨y,rfl⟩ := (exact₄ _ _ x).mp h
  rw [Subsingleton.elim y 0,map_zero]

lemma abs_surj [∀ i, Subsingleton (H2 ((s i).loc ρ))] :
    Surjective (Rel.abs ρ s) :=
  fun x => (exact₅ _ _ x).mp (Subsingleton.elim _ _)

lemma abs_bij [IsEmpty ι] : Bijective (Rel.abs ρ s) := by
  have : ∀ i, Subsingleton (H1 ((s i).loc ρ)) := fun i => isEmptyElim i
  have : ∀ i, Subsingleton (H2 ((s i).loc ρ)) := fun i => isEmptyElim i
  exact ⟨abs_inj .., abs_surj ρ s⟩

omit [IsTopologicalGroup G] in
lemma fst_bij [IsEmpty ι] : Bijective (fst ρ s) :=
  ⟨fun _ _ h => Subtype.ext (Prod.ext h (Subsingleton.elim ..)),
    fun x => (exact₂ _ _ x).mp (Subsingleton.elim _ _)⟩

lemma finite_r2 [Finite (H2 ρ)] [Finite ι]
    [∀ i, Finite (H1 ((s i).loc ρ))] : Finite (R2 s ρ) :=
  fin_exact (exact₄ _ _)

omit [IsTopologicalGroup G] in
lemma finite_z1 [Finite (R1 s ρ)] [Finite ι]
    [∀ i, Finite (H1 ((s i).loc ρ))] : Finite (Z1 ρ) :=
  fin_exact (exact₂ ρ s)

lemma finite_h2 [Finite (R2 s ρ)] [Finite ι]
    [∀ i, Finite (H2 ((s i).loc ρ))] : Finite (H2 ρ) :=
  fin_exact (exact₅ ρ s)

lemma euler [Finite M] [Finite (Z1 ρ)] [Finite (H2 ρ)] [Finite ι]
    [∀ i, Finite (H1 ((s i).loc ρ))] :
    logCard (R2 s ρ) - logCard (R1 s ρ) =
    logCard (H2 ρ) - logCard (Z1 ρ) - lr (resTwo ρ s) +
    logCard (∀ i, H1 ((s i).loc ρ)) - logCard (∀ i, ((s i).loc ρ).invs) := by
  have := finite_r2 ρ s
  linear_combination
    lc_exact (exact₄ ρ s) - lc_exact (exact₅ ρ s) - lc_exact (exact₃ ρ s)
    + lc_exact (exact₂ ρ s) - lc_exact (exact₁ ρ s) - lr_inj (inj ρ s)

end Rel

end OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate
