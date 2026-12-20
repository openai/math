module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.CoefficientMaps
public import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.TateActions

/-!
# Inflation and coefficient sequences
-/

@[expose] public noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M]
    [TopologicalSpace N] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]
    {ρ : Action G M} {σ : Action G N}

-- API in topological groups; we routinely include these hypotheses.

open Topology

namespace Z2
variable (x : Z2 ρ)

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma one_left (g : G) : x 1 g = x 1 1 := by simpa using x.coc 1 1 g

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma one_right (g : G) : x g 1 = ρ g (x 1 1) := by
  simpa using (x.coc g 1 1).symm

end Z2

lemma H2.induction_norm {motive : H2 ρ → Prop} (h : H2 ρ)
    (norm : ∀ x : Z2 ρ, x 1 1 = 0 → motive x.cls) : motive h := by
  induction h using H2.induction with
  | cls x =>
    simpa using norm (x - ρ.d2 (ContinuousMap.const _ (x 1 1))) (by simp)

namespace Pull

variable {β : Action H N} (u : Pull ρ β)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma z1_d (x : M) : u.z1 (ρ.d x) = β.d (u.add x) := by ext; simp [u.act]

def c1 (x : C(G, M)) : C(H, N) :=
  ⟨_, u.continuous.comp (x.continuous.comp u.cont)⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M]
  [IsTopologicalAddGroup N] in
@[simp] lemma c1_apply (x : C(G, M)) (g : H) : u.c1 x g = u.add (x (u.grp g)) := rfl

lemma z2_d (x : C(G, M)) : u.z2 (ρ.d2 x) = β.d2 (u.c1 x) := by ext; simp [u.act]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M]
  [IsTopologicalAddGroup N] in
lemma fixed (x : M) (g : H) (hg : u.grp g = 1) : β g (u.add x) = u.add x := by
  rw [← u.act, hg, ρ.one]

structure Inflation : Prop where
  quotient : IsQuotientMap u.grp
  emb : IsEmbedding u.add
  fixed_surj (x : N) : (∀ g, u.grp g = 1 → β g x = x) → x ∈ Set.range u.add

namespace Inflation
variable {u} (h : u.Inflation)
include h

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M]
  [IsTopologicalAddGroup N] in
lemma inj : Injective u.add := h.emb.injective

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M]
  [IsTopologicalAddGroup N] in
lemma surj : Surjective u.grp := h.quotient.surjective

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma invs : Bijective u.invs := by
  refine ⟨fun x y e => Subtype.ext (h.inj (congrArg Subtype.val e)), ?_⟩
  rintro ⟨x,hx⟩
  rw [β.mem_invs] at hx
  obtain ⟨y,rfl⟩ := h.fixed_surj x (fun g _ => hx g)
  refine ⟨⟨y,(ρ.mem_invs _).mpr ?_⟩,rfl⟩
  rintro g
  obtain ⟨i,rfl⟩ := h.surj g
  exact h.inj (by rw [u.act, hx])

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma z1 : Injective u.z1 := fun _ _ e => Z1.ext fun g =>
  let ⟨_,hi⟩ := h.surj g
  h.inj (hi ▸ Z1.ext_iff.mp e _)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma z2 : Injective u.z2 := by
  intro x y e
  ext g j
  obtain ⟨i,rfl⟩ := h.surj g
  obtain ⟨k,rfl⟩ := h.surj j
  exact h.inj (Z2.ext_iff.mp e i k)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma h1 : Injective u.h1 := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using H1.induction with
  | cls x =>
    simp only [h1_cls, Z1.cls_eq_zero]
    rintro ⟨y,e⟩
    obtain ⟨z,rfl⟩ := h.fixed_surj y (by
      intro g hg
      simpa [hg, sub_eq_zero] using Z1.ext_iff.mp e g)
    exact ⟨z, h.z1 (by rw [u.z1_d, e])⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma c1 {b : C(H, N)} (hb : ∀ g, u.grp g = 1 → b g = 0)
    (dl : ∀ g, u.grp g = 1 → ∀ i, β.d2 b g i = 0)
    (dr : ∀ g, u.grp g = 1 → ∀ i, β.d2 b i g = 0) :
    ∃ y, u.c1 y = b := by
  have e {i j} (eq : u.grp i = u.grp j) : b i = b j := by
    have z : u.grp (i⁻¹ * j) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
    symm; simpa [hb _ z, neg_add_eq_zero] using dr _ z i
  have h' (g : G) : ∃ y, ∀ i, u.grp i = g → u.add y = b i := by
    obtain ⟨i,rfl⟩ := h.surj g
    obtain ⟨x,hx⟩ := h.fixed_surj (b i) (by
      intro k hk
      simpa [hb _ hk, e (show u.grp (k * i) = u.grp i by simp [hk]), sub_eq_zero] using dl k hk i)
    exact ⟨x, fun j hj => hx.trans (e hj.symm)⟩

  choose y hy using h'
  have t : (u.add ∘ y) ∘ u.grp = b := funext fun i => hy _ i rfl
  exact ⟨⟨y, h.emb.continuous_iff.mpr (h.quotient.continuous_iff.mpr (t ▸ b.continuous))⟩,
    ContinuousMap.ext (congrFun t)⟩

lemma descend {x : Z1 β} (hx : ∀ g, u.grp g = 1 → x g = 0) :
    ∃ y, u.z1 y = x := by
  obtain ⟨b,hb⟩ := h.c1 (b := x.toC) hx (by simp) (by simp)
  obtain ⟨y,rfl⟩ := (ρ.d2_eq_zero b).mp (h.z2 (by simp [u.z2_d, hb]))
  exact ⟨y, Z1.toC_injective hb⟩

end Inflation
end Pull

variable {β : Action H N}

/-- Adjust the representative of a coboundary so it vanishes on a subgroup. -/
lemma Z2.adjust (x : Z2 ρ) (U : Subgroup G)
    [Subsingleton (H1 (ρ.res U))]
    (z : x.cls = 0) (hx : ∀ g ∈ U, ∀ i ∈ U, x g i = 0) :
    ∃ b, ρ.d2 b = x ∧ ∀ g ∈ U, b g = 0 := by
  obtain ⟨b,rfl⟩ := x.cls_eq_zero.mp z
  obtain ⟨y,hy⟩ := ((ρ.res U).d2_eq_zero
    ⟨_, b.continuous.comp (continuous_subtype_val (p := (· ∈ U)))⟩).mp
      (Z2.ext fun g i => hx g g.property i i.property)
  obtain ⟨a,rfl⟩ := y.cls_eq_zero.mp (Subsingleton.elim _ _)
  exact ⟨b - (ρ.d a).toC, by simp, fun g hg =>
    sub_eq_zero.mpr (DFunLike.congr_fun hy ⟨g,hg⟩).symm⟩

lemma Z2.adjust_fixed (x : Z2 ρ) (U : Subgroup G) [U.Normal]
    [Subsingleton (H1 (ρ.res U))]
    (z : x.cls = 0)
    (hl : ∀ g ∈ U, ∀ i, x g i = 0)
    (hr : ∀ g ∈ U, ∀ i, x i g = 0) :
    ∃ b, ρ.d2 b = x ∧ ∀ g ∈ U, ∀ i, ρ g (b i) = b i := by

  obtain ⟨b,rfl,hb⟩ := x.adjust U z (fun g hg i _ => hl g hg i)
  refine ⟨b,rfl,fun g hg i => ?_⟩
  have hj : i⁻¹ * g * i ∈ U := Subgroup.Normal.conj_mem' inferInstance g hg i
  calc
    _ = b (g * i) := by simpa [hb g hg, sub_eq_zero] using hl g hg i
    _ = _ := by rw [mul_assoc] at hj; simpa [hb _ hj, mul_assoc, neg_add_eq_zero] using hr _ hj i

lemma Pull.Inflation.h2 {u : Pull ρ β} (h : u.Inflation)
    [Subsingleton (H1 (β.res u.grp.ker))] : Injective u.h2 := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using H2.induction_norm with
  | norm x hx =>
    rw [Pull.h2_cls]
    intro z
    obtain ⟨b,e,hb⟩ := (u.z2 x).adjust u.grp.ker z (by
      simp only [MonoidHom.mem_ker]
      intro g hg i hi
      simp [hg, hi, hx])
    obtain ⟨c,rfl⟩ := h.c1 hb
      (fun g hg i => by rw [e, z2_apply, hg, x.one_left, hx, map_zero])
      (fun g hg i => by rw [e, z2_apply, hg, x.one_right, hx, map_zero, map_zero])
    exact x.cls_eq_zero.mpr ⟨c, h.z2 (by rw [u.z2_d, e])⟩

namespace Action
variable (ρ)

def hom : G →* AddMonoid.End M where
  toFun := ρ
  map_one' := DFunLike.ext _ _ ρ.one
  map_mul' g h := DFunLike.ext _ _ (ρ.mul g h)

abbrev ker := ρ.hom.ker

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma mem_ker (g : G) : g ∈ ρ.ker ↔ ∀ x, ρ g x = x :=
  DFunLike.ext_iff

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma ker_closed [T2Space M] : IsClosed (ρ.ker : Set G) := by
  change IsClosed {g | g ∈ ρ.ker}
  simp_rw [ρ.mem_ker, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma ker_open [DiscreteTopology M] [Finite M] : IsOpen (ρ.ker : Set G) := by
  change IsOpen {g | g ∈ ρ.ker}
  simp_rw [ρ.mem_ker, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun x =>
    (isOpen_discrete (α := M) {x}).preimage (show Continuous fun g => ρ g x by fun_prop)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M] in
lemma inflation (f : H →* G) (hf : Continuous f) (q : IsQuotientMap f) :
    (ρ.pull f hf).Inflation :=
  ⟨q,IsEmbedding.id,fun x _ => ⟨x,rfl⟩⟩

variable {U : Subgroup G} [U.Normal]

abbrev quot (h : U ≤ ρ.ker) : Action (G ⧸ U) M :=
  ρ.descend U (fun _ hg => (ρ.mem_ker _).mp (h hg))

omit [IsTopologicalAddGroup M] in
@[simp] lemma quot_apply (h : U ≤ ρ.ker) (g : G) :
    (ρ.quot h) (QuotientGroup.mk' U g) = ρ g := rfl

def inflate (h : U ≤ ρ.ker) : Pull (ρ.quot h) ρ :=
  ⟨QuotientGroup.mk' U, AddMonoidHom.id _, QuotientGroup.continuous_mk, continuous_id,
    fun _ _ => rfl⟩

omit [IsTopologicalAddGroup M] in
lemma inflate_good (h : U ≤ ρ.ker) : (ρ.inflate h).Inflation :=
  ⟨QuotientGroup.isQuotientMap_mk U,IsEmbedding.id,fun x _ => ⟨x,rfl⟩⟩

/-- An invariant subgroup. -/
def Stable (S : AddSubgroup M) : Prop := ∀ g, ∀ ⦃x⦄, x ∈ S → ρ g x ∈ S

variable {S : AddSubgroup M}

def sub (h : ρ.Stable S) : Action G S where
  act g := ((ρ g).comp S.subtype).codRestrict _ (fun x => h g x.property)
  one x := Subtype.ext (ρ.one x)
  mul g i x := Subtype.ext (ρ.mul g i x)
  cont := continuous_induced_rng.mpr (show Continuous (fun p : G × S => ρ p.1 p.2) by fun_prop)

def subtype (h : ρ.Stable S) : Arrow (ρ.sub h) ρ :=
  ⟨S.subtype,continuous_subtype_val,fun _ _ => rfl⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma sub_apply (h : ρ.Stable S) (g : G) (x : S) :
    ((ρ.sub h) g x).val = ρ g x := rfl

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
@[simp] lemma subtype_apply (h : ρ.Stable S) (x : S) :
    ρ.subtype h x = x.val := rfl

variable (U)

omit [IsTopologicalGroup G] in
lemma invs_stable : ρ.Stable (ρ.res U).invs := by
  intro g x hx
  rw [mem_invs] at hx ⊢
  rintro ⟨i,hi⟩
  specialize hx ⟨g⁻¹ * i * g, Subgroup.Normal.conj_mem' inferInstance i hi g⟩
  change ρ (g⁻¹ * i * g) x = x at hx
  change ρ i (ρ g x) = ρ g x
  simpa [← ρ.mul, mul_assoc] using congrArg (ρ g) hx

omit [IsTopologicalGroup G] in
lemma invs_ker : U ≤ (ρ.sub (ρ.invs_stable U)).ker := by
  intro g hg
  rw [mem_ker]
  rintro ⟨x,hx⟩
  exact Subtype.ext (((ρ.res U).mem_invs x).mp hx ⟨g,hg⟩)

abbrev onInv := (ρ.sub (ρ.invs_stable U)).quot (ρ.invs_ker U)

def inflateInv : Pull (ρ.onInv U) ρ :=
  (ρ.subtype _).pull.comp ((ρ.sub _).inflate (ρ.invs_ker U))

lemma inflateInv_good : (ρ.inflateInv U).Inflation where
  quotient := QuotientGroup.isQuotientMap_mk U
  emb := .subtypeVal
  fixed_surj x hx := ⟨⟨x, ((ρ.res U).mem_invs _).mpr fun g =>
    hx g (QuotientGroup.eq_one_iff _ |>.mpr g.property)⟩,rfl⟩

lemma inflateInv_h2 [Subsingleton (H1 (ρ.res U))] : Injective (ρ.inflateInv U).h2 := by
  have e : (ρ.inflateInv U).grp.ker = U := QuotientGroup.ker_mk' U
  have : Subsingleton (H1 (ρ.res (ρ.inflateInv U).grp.ker)) := by rw [e]; infer_instance
  exact (ρ.inflateInv_good U).h2

end Action

/-! ## Naturality -/

variable {P M' N' P' : Type*} [AddCommGroup P] [AddCommGroup M'] [AddCommGroup N']
    [AddCommGroup P'] [TopologicalSpace P] [TopologicalSpace M']
    [TopologicalSpace N'] [TopologicalSpace P'] [IsTopologicalAddGroup P]
    [IsTopologicalAddGroup M'] [IsTopologicalAddGroup N'] [IsTopologicalAddGroup P']
    {τ : Action G P} {ρ' : Action H M'} {σ' : Action H N'} {τ' : Action H P'}
    {f : Arrow ρ σ} {g : Arrow σ τ}
    {f' : Arrow ρ' σ'} {g' : Arrow σ' τ'}
    {u : Pull ρ ρ'} {v : Pull σ σ'} {w : Pull τ τ'}

structure Square (f : Arrow ρ σ) (f' : Arrow ρ' σ')
    (u : Pull ρ ρ') (v : Pull σ σ') : Prop where
  grp : u.grp = v.grp
  comm (x : M) : v.add (f x) = f' (u.add x)

namespace Square
variable (e : Square f f' u v)
include e

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup M]
  [IsTopologicalAddGroup N] [IsTopologicalAddGroup M'] [IsTopologicalAddGroup N'] in
lemma pull : v.comp f.pull = f'.pull.comp u :=
  Pull.ext (DFunLike.congr_fun e.grp.symm) e.comm

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma c1 (x : C(G, M)) : v.c1 (f.c1 x) = f'.c1 (u.c1 x) := by
  ext; simp [e.comm, e.grp]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma invs (x : ρ.invs) : v.invs (f.invs x) = f'.invs (u.invs x) := by
  rw [← Arrow.pull_invs, ← Pull.comp_invs, e.pull, Pull.comp_invs, Arrow.pull_invs]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma z1 (x : Z1 ρ) : v.z1 (f.z1 x) = f'.z1 (u.z1 x) := by
  rw [← Arrow.pull_z1, ← Pull.comp_z1, e.pull, Pull.comp_z1, Arrow.pull_z1]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma h1 (x : H1 ρ) : v.h1 (f.h1 x) = f'.h1 (u.h1 x) := by
  rw [← Arrow.pull_h1, ← Pull.comp_h1, e.pull, Pull.comp_h1, Arrow.pull_h1]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma z2 (x : Z2 ρ) : v.z2 (f.z2 x) = f'.z2 (u.z2 x) := by
  rw [← Arrow.pull_z2, ← Pull.comp_z2, e.pull, Pull.comp_z2, Arrow.pull_z2]

lemma h2 (x : H2 ρ) : v.h2 (f.h2 x) = f'.h2 (u.h2 x) := by
  rw [← Arrow.pull_h2, ← Pull.comp_h2, e.pull, Pull.comp_h2, Arrow.pull_h2]

end Square

namespace Short
variable (h : Short f g) (h' : Short f' g')
include h

lemma natural_low (e : Square f f' u v) (d : Square g g' v w)
    (x : τ.invs) :
    u.h1 (h.low.δ x) = h'.low.δ (w.invs x) := by
  obtain ⟨b,hb⟩ := h.surj x
  obtain ⟨y,hy⟩ := (h.z1 (σ.d b)).mp (by rw [g.z1_d, hb]; exact x.property)
  rw [h.low_eq x hb hy, Pull.h1_cls]
  symm
  apply h'.low_eq (b := v.add b)
  · rw [← d.comm, hb, Pull.invs_val]
  · rw [← e.z1, hy, Pull.z1_d]

lemma natural_high (e : Square f f' u v) (d : Square g g' v w)
    (x : Z1 τ) :
    u.h2 (h.high.δ x) = h'.high.δ (w.z1 x) := by
  obtain ⟨b,hb⟩ := h.c1_surj x.toC
  obtain ⟨y,hy⟩ := (h.z2 (σ.d2 b)).mp (by simp [hb])
  rw [h.high_eq x hb hy, Pull.h2_cls]
  symm
  apply h'.high_eq (b := v.c1 b)
  · rw [← d.c1, hb]; rfl
  · rw [← e.z2, hy, Pull.z2_d]

def bridge : H1 τ →+ H2 ρ :=
  H1.lift h.high.δ (by
    intro x
    obtain ⟨y,rfl⟩ := h.surj x
    exact (h.high.left _).mpr ⟨_, g.z1_d y⟩)

@[simp] lemma bridge_cls (x : Z1 τ) : h.bridge x.cls = h.high.δ x := rfl

lemma left : Exact g.h1 h.bridge := by
  intro x
  constructor
  · induction x using H1.induction
    intro hx
    obtain ⟨y,rfl⟩ := (h.high.left _).mp hx
    exact ⟨y.cls,rfl⟩
  · rintro ⟨y,rfl⟩
    induction y using H1.induction
    exact h.high.left.apply_apply_eq_zero _

lemma right : Exact h.bridge f.h2 := by
  intro x
  rw [h.high.right x]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.cls,rfl⟩
  · rintro ⟨y,rfl⟩
    induction y using H1.induction
    exact ⟨_,rfl⟩

lemma natural_bridge (e : Square f f' u v) (d : Square g g' v w)
    (x : H1 τ) :
    u.h2 (h.bridge x) = h'.bridge (w.h1 x) := by
  induction x using H1.induction
  exact h.natural_high h' e d _

end Short

namespace Action
variable (ρ) (n : ℕ)

def times : Arrow ρ ρ := n • Arrow.id _

omit [IsTopologicalGroup G] in
@[simp] lemma times_apply (x : M) : ρ.times n x = n • x := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma square_times (u : Pull ρ ρ') : Square (ρ.times n) (ρ'.times n) u u :=
  ⟨rfl, fun x => map_nsmul u.add n x⟩

omit [IsTopologicalGroup G] in
@[simp] lemma times_invs (x : ρ.invs) : (ρ.times n).invs x = n • x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma times_c1 (x : C(G, M)) : (ρ.times n).c1 x = n • x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma times_z1 (x : Z1 ρ) : (ρ.times n).z1 x = n • x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma times_z2 (x : Z2 ρ) : (ρ.times n).z2 x = n • x := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma times_h1 (x : H1 ρ) : (ρ.times n).h1 x = n • x := by
  induction x using H1.induction; rfl

@[simp] lemma times_h2 (x : H2 ρ) : (ρ.times n).h2 x = n • x := by
  induction x using H2.induction; rfl

end Action

end OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate
