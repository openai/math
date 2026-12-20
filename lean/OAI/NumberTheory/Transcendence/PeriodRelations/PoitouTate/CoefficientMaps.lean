module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.SecondCohomology
public import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.FiniteGroups

/-!
# Actions and coefficient maps

Functoriality, coefficient sequences and absolute cohomology.
-/

@[expose] public noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] [IsTopologicalAddGroup P]
    {ρ : Action G M} {σ : Action G N} {τ : Action G P}

-- API in topological groups; we routinely include these hypotheses.

namespace Action
variable (ρ)

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma inv_apply (g : G) (x : M) : ρ g⁻¹ (ρ g x) = x := by
  rw [← ρ.mul, inv_mul_cancel, ρ.one]

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma apply_inv (g : G) (x : M) : ρ g (ρ g⁻¹ x) = x := by
  rw [← ρ.mul, mul_inv_cancel, ρ.one]

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma bij (g : G) : Bijective (ρ g) :=
  ⟨(show LeftInverse _ _ from ρ.inv_apply g).injective,
    fun x => ⟨_, ρ.apply_inv g x⟩⟩

/-- Invariants, as subgroup. -/
abbrev invs := ρ.d.ker

omit [IsTopologicalGroup G] in
lemma mem_invs (x : M) : x ∈ ρ.invs ↔ ∀ g, ρ g x = x := by
  simp [invs, Z1.ext_iff, sub_eq_zero]

def fixed (R : Type*) [Semiring R] [Module R M] [ρ.Linear R] : Submodule R M where
  __ := ρ.invs
  smul_mem' := by
    intro r x h
    exact (ρ.mem_invs _).mpr fun g => by rw [ρ.map_smul, (ρ.mem_invs x).mp h]

end Action

namespace Arrow
variable (f : Arrow ρ σ)

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
@[simp] lemma coe_toAddMonoidHom : (f.toAddMonoidHom : M → N) = f := rfl

def id (ρ : Action G M) : Arrow ρ ρ where
  __ := AddMonoidHom.id _
  cont := continuous_id
  comm _ _ := rfl

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma id_apply (x : M) : id ρ x = x := rfl

def comp (g : Arrow σ τ) (f : Arrow ρ σ) : Arrow ρ τ where
  __ := g.toAddMonoidHom.comp f.toAddMonoidHom
  cont := g.continuous.comp f.continuous
  comm := by simp [Arrow.act]

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]
  [IsTopologicalAddGroup P] in
@[simp] lemma comp_apply (g : Arrow σ τ) (x : M) : g.comp f x = g (f x) := rfl

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
@[simp] lemma id_comp : (id σ).comp f = f := rfl

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
@[simp] lemma comp_id : f.comp (id ρ) = f := rfl

def restrict (h : H →* G) (hh : Continuous h) : Arrow (ρ.comp h hh) (σ.comp h hh) :=
  ⟨f.toAddMonoidHom, f.cont, fun g => f.comm (h g)⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
@[simp] lemma restrict_apply (h : H →* G) (hh : Continuous h) (x : M) :
    f.restrict h hh x = f x := rfl

abbrev res (U : Subgroup G) := f.restrict U.subtype continuous_subtype_val

def invs : ρ.invs →+ σ.invs :=
  (f.toAddMonoidHom.comp ρ.invs.subtype).codRestrict _ (by
    rintro ⟨x,hx⟩
    exact (σ.mem_invs (f x)).mpr fun g => by rw [← f.act, (ρ.mem_invs x).mp hx])

omit [IsTopologicalGroup G] in
@[simp] lemma invs_apply (x : ρ.invs) : (f.invs x).val = f x := rfl

instance : Zero (Arrow ρ σ) :=
  ⟨⟨0, continuous_const,
    by simp⟩⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
@[simp] lemma zero_apply (x : M) :
    (0 : Arrow ρ σ) x = 0 := rfl

instance : Add (Arrow ρ σ) :=
  ⟨fun a b => ⟨a.toAddMonoidHom + b.toAddMonoidHom, a.continuous.add b.continuous,
    by simp [Arrow.act]⟩⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma add_apply (a b : Arrow ρ σ) (x : M) :
    (a + b : Arrow ρ σ) x = a x + b x := rfl

instance : Sub (Arrow ρ σ) :=
  ⟨fun a b => ⟨a.toAddMonoidHom - b.toAddMonoidHom, a.continuous.sub b.continuous,
    by simp [Arrow.act]⟩⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma sub_apply (a b : Arrow ρ σ) (x : M) :
    (a - b : Arrow ρ σ) x = a x - b x := rfl

instance : Neg (Arrow ρ σ) :=
  ⟨fun a => ⟨-a.toAddMonoidHom, a.continuous.neg,
    by simp [Arrow.act]⟩⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma neg_apply (a : Arrow ρ σ) (x : M) :
    (-a : Arrow ρ σ) x = -a x := rfl

instance : SMul ℕ (Arrow ρ σ) :=
  ⟨fun r a => ⟨r • a.toAddMonoidHom, a.continuous.const_smul _,
    by simp [Arrow.act]⟩⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma nsmul_apply (r : ℕ) (a : Arrow ρ σ) (x : M) :
    (r • a : Arrow ρ σ) x = r • a x := rfl

instance : SMul ℤ (Arrow ρ σ) :=
  ⟨fun r a => ⟨r • a.toAddMonoidHom, a.continuous.const_smul _,
    by simp [Arrow.act]⟩⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma zsmul_apply (r : ℤ) (a : Arrow ρ σ) (x : M) :
    (r • a : Arrow ρ σ) x = r • a x := rfl

instance : AddCommGroup (Arrow ρ σ) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

omit [IsTopologicalGroup G] in
@[simp] lemma invs_id (x : ρ.invs) : (id ρ).invs x = x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma invs_comp (g : Arrow σ τ) (x : ρ.invs) :
    (g.comp f).invs x = g.invs (f.invs x) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma invs_zero (x : ρ.invs) : (0 : Arrow ρ σ).invs x = 0 := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma invs_add (g : Arrow ρ σ) (x : ρ.invs) :
    (f + g).invs x = f.invs x + g.invs x := rfl

omit [IsTopologicalGroup G] in
lemma invs_leftInv {g : Arrow σ ρ} (h : g.comp f = id ρ) :
    LeftInverse g.invs f.invs := fun x => by rw [← invs_comp, h, invs_id]

omit [IsTopologicalGroup G] in
@[simp] lemma z1_id (x : Z1 ρ) : (id ρ).z1 x = x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma z1_comp (g : Arrow σ τ) (x : Z1 ρ) :
    (g.comp f).z1 x = g.z1 (f.z1 x) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma z1_zero (x : Z1 ρ) : (0 : Arrow ρ σ).z1 x = 0 := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma z1_add (g : Arrow ρ σ) (x : Z1 ρ) :
    (f + g).z1 x = f.z1 x + g.z1 x := rfl

omit [IsTopologicalGroup G] in
lemma z1_leftInv {g : Arrow σ ρ} (h : g.comp f = id ρ) :
    LeftInverse g.z1 f.z1 := fun x => by rw [← z1_comp, h, z1_id]

omit [IsTopologicalGroup G] in
@[simp] lemma z2_id (x : Z2 ρ) : (id ρ).z2 x = x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma z2_comp (g : Arrow σ τ) (x : Z2 ρ) :
    (g.comp f).z2 x = g.z2 (f.z2 x) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma z2_zero (x : Z2 ρ) : (0 : Arrow ρ σ).z2 x = 0 := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma z2_add (g : Arrow ρ σ) (x : Z2 ρ) :
    (f + g).z2 x = f.z2 x + g.z2 x := rfl

omit [IsTopologicalGroup G] in
lemma z2_leftInv {g : Arrow σ ρ} (h : g.comp f = id ρ) :
    LeftInverse g.z2 f.z2 := fun x => by rw [← z2_comp, h, z2_id]

omit [IsTopologicalGroup G] in
@[simp] lemma c1_id (x : C(G, M)) : (id ρ).c1 x = x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma c1_comp (g : Arrow σ τ) (x : C(G, M)) :
    (g.comp f).c1 x = g.c1 (f.c1 x) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma c1_zero (x : C(G, M)) : (0 : Arrow ρ σ).c1 x = 0 := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma c1_add (g : Arrow ρ σ) (x : C(G, M)) :
    (f + g).c1 x = f.c1 x + g.c1 x := rfl

omit [IsTopologicalGroup G] in
lemma c1_leftInv {g : Arrow σ ρ} (h : g.comp f = id ρ) :
    LeftInverse g.c1 f.c1 := fun x => by rw [← c1_comp, h, c1_id]

omit [IsTopologicalGroup G] in
@[simp] lemma h1_id (x : H1 ρ) : (id ρ).h1 x = x := by
  induction x using H1.induction; rfl

omit [IsTopologicalGroup G] in
@[simp] lemma h1_comp (g : Arrow σ τ) (x : H1 ρ) :
    (g.comp f).h1 x = g.h1 (f.h1 x) := by
  induction x using H1.induction; rfl

omit [IsTopologicalGroup G] in
@[simp] lemma h1_zero (x : H1 ρ) : (0 : Arrow ρ σ).h1 x = 0 := by
  induction x using H1.induction; rfl

omit [IsTopologicalGroup G] in
@[simp] lemma h1_add (g : Arrow ρ σ) (x : H1 ρ) :
    (f + g).h1 x = f.h1 x + g.h1 x := by
  induction x using H1.induction; rfl

omit [IsTopologicalGroup G] in
lemma h1_leftInv {g : Arrow σ ρ} (h : g.comp f = id ρ) :
    LeftInverse g.h1 f.h1 := fun x => by rw [← h1_comp, h, h1_id]

@[simp] lemma h2_id (x : H2 ρ) : (id ρ).h2 x = x := by
  induction x using H2.induction; rfl

@[simp] lemma h2_comp (g : Arrow σ τ) (x : H2 ρ) :
    (g.comp f).h2 x = g.h2 (f.h2 x) := by
  induction x using H2.induction; rfl

@[simp] lemma h2_zero (x : H2 ρ) : (0 : Arrow ρ σ).h2 x = 0 := by
  induction x using H2.induction; rfl

@[simp] lemma h2_add (g : Arrow ρ σ) (x : H2 ρ) :
    (f + g).h2 x = f.h2 x + g.h2 x := by
  induction x using H2.induction; rfl

lemma h2_leftInv {g : Arrow σ ρ} (h : g.comp f = id ρ) :
    LeftInverse g.h2 f.h2 := fun x => by rw [← h2_comp, h, h2_id]

omit [IsTopologicalGroup G] in
lemma invs_inj (hi : Injective f) : Injective f.invs := fun _ _ h =>
  Subtype.ext (hi (congrArg Subtype.val h))

omit [IsTopologicalGroup G] in
lemma c1_inj (hi : Injective f) : Injective f.c1 := fun _ _ h =>
  ContinuousMap.ext fun g => hi (DFunLike.congr_fun h g)

omit [IsTopologicalGroup G] in
lemma z1_inj (hi : Injective f) : Injective f.z1 := fun _ _ h =>
  Z1.ext fun g => hi (Z1.ext_iff.mp h g)

omit [IsTopologicalGroup G] in
lemma z2_inj (hi : Injective f) : Injective f.z2 := fun _ _ h =>
  Z2.ext fun g k => hi (Z2.ext_iff.mp h g k)

open Topology

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma bij_split (hf : IsEmbedding f) (hs : Surjective f) :
    ∃ i : Arrow σ ρ, i.comp f = id ρ ∧ f.comp i = id σ := by
  obtain ⟨g, hg⟩ := hs.hasRightInverse
  have e (x : N) : f (g x) = x := hg x
  let i : Arrow σ ρ := {
    toFun := g
    map_zero' := hf.injective (by rw [e, map_zero])
    map_add' x y := hf.injective (by rw [e, map_add, e, e])
    cont := hf.continuous_iff.mpr (by simp [Function.comp_def, e]; exact continuous_id)
    comm := fun x y => hf.injective (by rw [e, f.act, e])
  }
  exact ⟨i, DFunLike.ext _ _ fun x => hf.injective (e (f x)), DFunLike.ext _ _ e⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma embedding [DiscreteTopology N] (hf : Injective f) : IsEmbedding f := by
  obtain ⟨g,h⟩ := hf.hasLeftInverse
  exact IsEmbedding.of_comp f.continuous (continuous_of_discreteTopology (f := g))
    (by rw [h.comp_eq_id]; exact IsEmbedding.id)

omit [IsTopologicalGroup G] in
lemma invs_bij (he : IsEmbedding f) (hs : Surjective f) :
    Bijective f.invs := by
  obtain ⟨g,h,k⟩ := f.bij_split he hs
  exact ⟨(f.invs_leftInv  h).injective, fun y => ⟨_, g.invs_leftInv  k y⟩⟩

omit [IsTopologicalGroup G] in
lemma z1_bij (he : IsEmbedding f) (hs : Surjective f) :
    Bijective f.z1 := by
  obtain ⟨g,h,k⟩ := f.bij_split he hs
  exact ⟨(f.z1_leftInv  h).injective, fun y => ⟨_, g.z1_leftInv  k y⟩⟩

omit [IsTopologicalGroup G] in
lemma z2_bij (he : IsEmbedding f) (hs : Surjective f) :
    Bijective f.z2 := by
  obtain ⟨g,h,k⟩ := f.bij_split he hs
  exact ⟨(f.z2_leftInv  h).injective, fun y => ⟨_, g.z2_leftInv  k y⟩⟩

omit [IsTopologicalGroup G] in
lemma c1_bij (he : IsEmbedding f) (hs : Surjective f) :
    Bijective f.c1 := by
  obtain ⟨g,h,k⟩ := f.bij_split he hs
  exact ⟨(f.c1_leftInv  h).injective, fun y => ⟨_, g.c1_leftInv  k y⟩⟩

omit [IsTopologicalGroup G] in
lemma h1_bij (he : IsEmbedding f) (hs : Surjective f) :
    Bijective f.h1 := by
  obtain ⟨g,h,k⟩ := f.bij_split he hs
  exact ⟨(f.h1_leftInv  h).injective, fun y => ⟨_, g.h1_leftInv  k y⟩⟩

lemma h2_bij (he : IsEmbedding f) (hs : Surjective f) :
    Bijective f.h2 := by
  obtain ⟨g,h,k⟩ := f.bij_split he hs
  exact ⟨(f.h2_leftInv  h).injective, fun y => ⟨_, g.h2_leftInv  k y⟩⟩

end Arrow

open Topology

variable {f : Arrow ρ σ} {g : Arrow σ τ}

structure Kernel (f : Arrow ρ σ) (g : Arrow σ τ) : Prop where
  emb : IsEmbedding f
  ex : Exact f g

structure Short (f : Arrow ρ σ) (g : Arrow σ τ) : Prop extends Kernel f g where
  splits : ∃ i, Continuous i ∧ RightInverse i g

omit [IsTopologicalAddGroup P] [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma Short.mk_discrete [DiscreteTopology N] [DiscreteTopology P]
    (hi : Injective f) (hex : Exact f g) (hs : Surjective g) : Short f g where
  emb := f.embedding hi
  ex := hex
  splits := hs.hasRightInverse.imp fun _ h => ⟨continuous_of_discreteTopology,h⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M]
  [IsTopologicalAddGroup N] [IsTopologicalAddGroup P] in
lemma Kernel.restrict (h : Kernel f g) (u : H →* G) (hu : Continuous u) :
    Kernel (f.restrict u hu) (g.restrict u hu) := ⟨h.emb,h.ex⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M]
  [IsTopologicalAddGroup N] [IsTopologicalAddGroup P] in
lemma Short.restrict (h : Short f g) (u : H →* G) (hu : Continuous u) :
    Short (f.restrict u hu) (g.restrict u hu) := ⟨h.toKernel.restrict u hu,h.splits⟩

namespace Kernel
variable (h : Kernel f g)
include h

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]
  [IsTopologicalAddGroup P] in
lemma inj : Injective f := h.emb.injective

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]
  [IsTopologicalAddGroup P] in
lemma zero : g.comp f = 0 := DFunLike.ext _ _ h.ex.apply_apply_eq_zero

omit [IsTopologicalGroup G] in
lemma c1 : Exact f.c1 g.c1 := by
  intro x
  constructor
  · intro hx
    choose y hy using fun i => (h.ex (x i)).mp (DFunLike.congr_fun hx i)
    exact ⟨⟨y, h.emb.continuous_iff.mpr ((funext hy : f ∘ y = x) ▸ x.continuous)⟩,
      ContinuousMap.ext hy⟩
  · rintro ⟨_,rfl⟩; rw [← Arrow.c1_comp, h.zero, Arrow.c1_zero]

omit [IsTopologicalGroup G] in
lemma z2 : Exact f.z2 g.z2 := by
  intro x
  constructor
  · intro hx
    choose y hy using fun i j => (h.ex (x i j)).mp (Z2.ext_iff.mp hx i j)
    refine ⟨⟨y, h.emb.continuous_iff.mpr ?_, ?_⟩, Z2.ext hy⟩
    · have : f ∘ uncurry y = uncurry x := funext fun _ => hy _ _
      exact this ▸ x.cont
    · intros
      apply h.inj
      simp [f.act, hy, x.coc]
  · rintro ⟨_,rfl⟩; rw [← Arrow.z2_comp, h.zero, Arrow.z2_zero]

lemma z1 : Exact f.z1 g.z1 := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (h.c1 x.toC).mp (by rw [Arrow.c1_toC, hx, map_zero])
    obtain ⟨y,rfl⟩ := (ρ.d2_eq_zero y).mp (f.z2_inj h.inj (by simp [hy]))
    exact ⟨y, Z1.toC_injective (by rw [← Arrow.c1_toC, hy])⟩
  · rintro ⟨_,rfl⟩; rw [← Arrow.z1_comp, h.zero, Arrow.z1_zero]

omit [IsTopologicalGroup G] in
lemma invs : Exact f.invs g.invs := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (h.ex x.val).mp (congrArg Subtype.val hx)
    have e := (σ.mem_invs _).mp x.property
    exact ⟨⟨y,(ρ.mem_invs _).mpr (fun i => h.inj (by rw [f.act, hy, e]))⟩, Subtype.ext hy⟩
  · rintro ⟨_,rfl⟩; rw [← Arrow.invs_comp, h.zero, Arrow.invs_zero]

end Kernel

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]
  [IsTopologicalAddGroup P] in
lemma Short.surj (h : Short f g) : Surjective g :=
  let ⟨_,_,he⟩ := h.splits; fun y => ⟨_,he y⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma Short.c1_surj (h : Short f g) : Surjective g.c1 := by
  obtain ⟨i,hi,e⟩ := h.splits
  exact fun x => ⟨⟨_, hi.comp x.continuous⟩, ContinuousMap.ext fun _ => e _⟩

/-! ## Coefficient sequences -/

def Action.low (ρ : Action G M) : Row ρ.invs M (Z1 ρ) (H1 ρ) where
  i := ρ.invs.subtype
  d := ρ.d
  p := H1.mk _
  inj := Subtype.val_injective
  left x := ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  right x := x.cls_eq_zero
  surj := H1.surjective _

def Action.high (ρ : Action G M) : Row (Z1 ρ) C(G, M) (Z2 ρ) (H2 ρ) where
  i := Z1.toC
  d := ρ.d2
  p := H2.mk _
  inj := Z1.toC_injective
  left := ρ.d2_eq_zero
  right x := x.cls_eq_zero
  surj := H2.surjective _

def Arrow.low (f : Arrow ρ σ) : Row.Map ρ.low σ.low where
  k := f.invs
  m := f.toAddMonoidHom
  n := f.z1
  c := f.h1
  i _ := rfl
  d := f.z1_d
  p _ := rfl

def Arrow.high (f : Arrow ρ σ) : Row.Map ρ.high σ.high where
  k := f.z1
  m := f.c1
  n := f.z2
  c := f.h2
  i _ := rfl
  d := f.z2_d
  p _ := rfl

namespace Short
variable (h : Short f g)
include h

lemma snakeLow : Row.Snake f.low g.low :=
  ⟨h.inj, h.ex, h.surj, f.z1_inj h.inj, h.z1⟩

def low : Six f.invs g.invs f.h1 g.h1 :=
  h.snakeLow.six

lemma low_eq (x : τ.invs) {b : N} {z : Z1 ρ}
    (hg : g b = x.val) (hf : f.z1 z = σ.d b) :
    h.low.δ x = z.cls := h.snakeLow.six_eq x b hg z hf

lemma snakeHigh : Row.Snake f.high g.high :=
  ⟨f.c1_inj h.inj, h.c1, h.c1_surj, f.z2_inj h.inj, h.z2⟩

def high : Six f.z1 g.z1 f.h2 g.h2 :=
  h.snakeHigh.six

lemma high_eq (x : Z1 τ) {b : C(G, N)} {z : Z2 ρ}
    (hg : g.c1 b = x.toC) (hf : f.z2 z = σ.d2 b) :
    h.high.δ x = z.cls := h.snakeHigh.six_eq x b hg z hf

end Short

/-! ## Absolute size -/

variable (ρ)

instance [Finite (Z1 ρ)] : Finite (H1 ρ) := .of_surjective _ (H1.surjective _)

omit [IsTopologicalGroup G] in
lemma fin_z1 [Finite M] [Finite (H1 ρ)] : Finite (Z1 ρ) :=
  fin_exact ρ.low.right

omit [IsTopologicalGroup G] in
lemma lc_z1 [Finite M] [Finite (Z1 ρ)] :
    logCard (Z1 ρ) = logCard M - logCard ρ.invs + logCard (H1 ρ) := by
  have a := lc_exact ρ.low.left
  rw [lr_inj ρ.low.inj] at a
  rw [lc_exact ρ.low.right, lr_surj ρ.low.surj, a]
  abel

/-! ## General pullback -/

variable {ρ} {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]

/-- Compatible pair of group homomorphism (backwards) and coefficient map
(forwards). -/
structure Pull (ρ : Action G M) (β : Action H N) where
  grp : H →* G
  add : M →+ N
  cont : Continuous grp
  continuous : Continuous add
  act : ∀ g x, add (ρ (grp g) x) = β g (add x)

namespace Pull
variable {β : Action H N} {γ : Action J P} (u : Pull ρ β) (v : Pull β γ)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma ext {u v : Pull ρ β} (g : ∀ h, u.grp h = v.grp h) (a : ∀ x, u.add x = v.add x) :
    u = v := by cases u; cases v; cases DFunLike.ext _ _ g; cases DFunLike.ext _ _ a; rfl

def arr : Arrow (ρ.comp u.grp u.cont) β :=
  ⟨u.add, u.continuous, u.act⟩

def invs : ρ.invs →+ β.invs :=
  (u.add.comp ρ.invs.subtype).codRestrict _ (by
    rintro ⟨x,hx⟩
    exact (β.mem_invs (u.add x)).mpr fun _ => by rw [← u.act, (ρ.mem_invs x).mp hx])

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
@[simp] lemma invs_val (x : ρ.invs) : (u.invs x).val = u.add x := rfl

def z1 : Z1 ρ →+ Z1 β := u.arr.z1.comp (Z1.comp ..)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
@[simp] lemma z1_apply (x : Z1 ρ) (g : H) :
    u.z1 x g = u.add (x (u.grp g)) := rfl

def h1 : H1 ρ →+ H1 β := u.arr.h1.comp (H1.comp ..)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
@[simp] lemma h1_cls (x : Z1 ρ) : u.h1 x.cls = (u.z1 x).cls := rfl

def z2 : Z2 ρ →+ Z2 β := u.arr.z2.comp (Z2.comp ..)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
@[simp] lemma z2_apply (x : Z2 ρ) (g h : H) :
    u.z2 x g h = u.add (x (u.grp g) (u.grp h)) := rfl

def h2 : H2 ρ →+ H2 β := u.arr.h2.comp (H2.comp ..)

@[simp] lemma h2_cls (x : Z2 ρ) : u.h2 x.cls = (u.z2 x).cls := rfl

def id (ρ : Action G M) : Pull ρ ρ where
  grp := MonoidHom.id _
  add := AddMonoidHom.id _
  cont := continuous_id
  continuous := continuous_id
  act _ _ := rfl

def comp (v : Pull β γ) (u : Pull ρ β) : Pull ρ γ where
  grp := u.grp.comp v.grp
  add := v.add.comp u.add
  cont := u.cont.comp v.cont
  continuous := v.continuous.comp u.continuous
  act := by simp [u.act, v.act]

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma id_grp (g : G) : (id ρ).grp g = g := rfl
omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma id_add (x : M) : (id ρ).add x = x := rfl
omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M]
  [IsTopologicalAddGroup N] [IsTopologicalAddGroup P] [IsTopologicalGroup J] in
@[simp] lemma comp_grp (g : J) : (v.comp u).grp g = u.grp (v.grp g) := rfl
omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M]
  [IsTopologicalAddGroup N] [IsTopologicalAddGroup P] [IsTopologicalGroup J] in
@[simp] lemma comp_add (x : M) : (v.comp u).add x = v.add (u.add x) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma twistAux (g h : G) : g * (g⁻¹ * h * g) = h * g := by simp [mul_assoc]

def twist (ρ : Action G M) (g : G) : Pull ρ ρ where
  grp :=
    { toFun := fun h => g⁻¹ * h * g
      map_one' := by simp
      map_mul' := by simp [mul_assoc] }
  add := ρ g
  cont := (continuous_const.mul continuous_id).mul continuous_const
  continuous := by fun_prop
  act := by simp [← ρ.mul, twistAux]

omit [IsTopologicalAddGroup M] in
@[simp] lemma twist_grp (g h : G) : (twist ρ g).grp h = g⁻¹ * h * g := rfl
omit [IsTopologicalAddGroup M] in
@[simp] lemma twist_add (g : G) (x : M) : (twist ρ g).add x = ρ g x := rfl

lemma twist_invs (g : G) (x : ρ.invs) : (twist ρ g).invs x = x :=
  Subtype.ext ((ρ.mem_invs _).mp x.property g)

lemma twist_z1 (g : G) (x : Z1 ρ) : (twist ρ g).z1 x = ρ.d (x g) + x := by
  ext h
  have e := x.mul g (g⁻¹ * h * g)
  rw [twistAux, x.mul, eq_comm, ← eq_sub_iff_add_eq] at e
  simp [e, sub_add_eq_add_sub]

lemma twist_h1 (g : G) (x : H1 ρ) : (twist ρ g).h1 x = x := by
  induction x using H1.induction
  simp [twist_z1]

lemma twist_h2 (g : G) (x : H2 ρ) : (twist ρ g).h2 x = x := by
  induction x using H2.induction with
  | cls x =>
    rw [h2_cls, ← sub_eq_zero, ← Z2.cls_sub, Z2.cls_eq_zero]
    refine ⟨⟨fun h => x g ((twist ρ g).grp h) - x h g, ?_⟩, ?_⟩
    · simp_rw [twist_grp]; fun_prop
    ext h k
    simp only [Action.d2_apply, ContinuousMap.coe_mk, map_sub, map_mul,
      Z2.sub_apply, z2_apply, twist_add]
    rw [eq_sub_iff_add_eq.mpr (x.coc g _ _), twist_grp, twist_grp, twistAux,
      eq_sub_iff_add_eq.mpr (x.coc h g _).symm, twistAux,
      eq_sub_of_add_eq' (x.coc h k g)]
    abel

omit [IsTopologicalGroup G] in
@[simp] lemma id_invs (x : ρ.invs) : (id ρ).invs x = x := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup J] in
@[simp] lemma comp_invs (x : ρ.invs) : (v.comp u).invs x = v.invs (u.invs x) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma id_z1 (x : Z1 ρ) : (id ρ).z1 x = x := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup J] in
@[simp] lemma comp_z1 (x : Z1 ρ) : (v.comp u).z1 x = v.z1 (u.z1 x) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma id_z2 (x : Z2 ρ) : (id ρ).z2 x = x := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup J] in
@[simp] lemma comp_z2 (x : Z2 ρ) : (v.comp u).z2 x = v.z2 (u.z2 x) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma id_h1 (x : H1 ρ) : (id ρ).h1 x = x := by
  induction x using H1.induction; rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup J] in
@[simp] lemma comp_h1 (x : H1 ρ) : (v.comp u).h1 x = v.h1 (u.h1 x) := by
  induction x using H1.induction; rfl

@[simp] lemma id_h2 (x : H2 ρ) : (id ρ).h2 x = x := by
  induction x using H2.induction; rfl

@[simp] lemma comp_h2 (x : H2 ρ) : (v.comp u).h2 x = v.h2 (u.h2 x) := by
  induction x using H2.induction; rfl

end Pull

def Arrow.pull (f : Arrow ρ σ) : Pull ρ σ :=
  ⟨MonoidHom.id _, f.toAddMonoidHom, continuous_id, f.continuous, f.act⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
@[simp] lemma Arrow.pull_grp (f : Arrow ρ σ) (g : G) : f.pull.grp g = g := rfl
omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
@[simp] lemma Arrow.pull_add (f : Arrow ρ σ) (x : M) : f.pull.add x = f x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma Arrow.pull_invs (f : Arrow ρ σ) (x : ρ.invs) :
    f.pull.invs x = f.invs x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma Arrow.pull_z1 (f : Arrow ρ σ) (x : Z1 ρ) :
    f.pull.z1 x = f.z1 x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma Arrow.pull_z2 (f : Arrow ρ σ) (x : Z2 ρ) :
    f.pull.z2 x = f.z2 x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma Arrow.pull_h1 (f : Arrow ρ σ) (x : H1 ρ) :
    f.pull.h1 x = f.h1 x := by
  induction x using H1.induction; rfl

@[simp] lemma Arrow.pull_h2 (f : Arrow ρ σ) (x : H2 ρ) :
    f.pull.h2 x = f.h2 x := by
  induction x using H2.induction; rfl

namespace Action
variable (ρ) (f : H →* G) (hf : Continuous f)

def pull : Pull ρ (ρ.comp f hf) :=
  ⟨f, AddMonoidHom.id _, hf, continuous_id, fun _ _ => rfl⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M] in
@[simp] lemma pull_grp : (ρ.pull f hf).grp = f := rfl
omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M] in
@[simp] lemma pull_add (x : M) : (ρ.pull f hf).add x = x := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
@[simp] lemma pull_z1 (x : Z1 ρ) :
    (ρ.pull f hf).z1 x = Z1.comp ρ f hf x := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
@[simp] lemma pull_z2 (x : Z2 ρ) :
    (ρ.pull f hf).z2 x = Z2.comp ρ f hf x := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
@[simp] lemma pull_h1 (x : H1 ρ) :
    (ρ.pull f hf).h1 x = H1.comp ρ f hf x := by
  induction x using H1.induction; rfl

@[simp] lemma pull_h2 (x : H2 ρ) :
    (ρ.pull f hf).h2 x = H2.comp ρ f hf x := by
  induction x using H2.induction; rfl

end Action

variable (u : H →* G) (hu : Continuous u)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma Arrow.z1_restrict (f : Arrow ρ σ) (x : Z1 ρ) :
    (f.restrict u hu).z1 (Z1.comp ρ u hu x) =
    Z1.comp σ u hu (f.z1 x) := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma Arrow.z2_restrict (f : Arrow ρ σ) (x : Z2 ρ) :
    (f.restrict u hu).z2 (Z2.comp ρ u hu x) =
    Z2.comp σ u hu (f.z2 x) := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma Arrow.h1_restrict (f : Arrow ρ σ) (x : H1 ρ) :
    (f.restrict u hu).h1 (H1.comp ρ u hu x) =
    H1.comp σ u hu (f.h1 x) := by
  induction x using H1.induction; rfl

lemma Arrow.h2_restrict (f : Arrow ρ σ) (x : H2 ρ) :
    (f.restrict u hu).h2 (H2.comp ρ u hu x) =
    H2.comp σ u hu (f.h2 x) := by
  induction x using H2.induction; rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate
