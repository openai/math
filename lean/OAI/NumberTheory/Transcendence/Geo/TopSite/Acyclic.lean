module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.Soft
public import OAI.NumberTheory.Transcendence.Geo.Topos.Fiber

/-!
# Acyclicity of flabby or soft sheaves

If a bounded below complex has flabby terms (or soft terms in the
paracompact Hausdorff case), then global sections has no cohomology
below the lowest stalkwise cohomological degree, and at that degree
one can compute its cohomology as global sections of the cohomology
sheaf. In particular global sections preserves acyclicity. Applying
this to a fiber, global sections preserves quasi-isomorphisms too.

We also check flabbiness of the terms in the Godement resolution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopSite Set

variable {X : Type} [TopologicalSpace X] {P : Set X → Prop}

namespace CxSh

def Patchable (A : CxSh (TopSite X)) (P : Set X → Prop) : Prop :=
  ∀ i ⦃W⦄, P W → (A.sheets i).Extends W

/-- Each term is flabby. -/
abbrev Flabby (A : CxSh (TopSite X)) : Prop :=
  ∀ i, (A.sheets i).Flabby

/-- Each term is soft. -/
abbrev Soft (A : CxSh (TopSite X)) : Prop :=
  ∀ i, (A.sheets i).Soft


abbrev gEval {S : Site} (A : CxSh S) (p : S.pt) : A.globalCx ⟶ₖ A.stalk p :=
  A.sectionEval (Sh.const S Unit) p ()

theorem global_gEval {S : Site} {A : CxSh S} {i} (s : A.globalCx.E i) :
    (A.sheets i).Global (fun p => (A.gEval p).f i s) :=
  Sheets.Hom.isGlobal s

variable {A : CxSh (TopSite X)} {i j : ℤ}

theorem Flabby.patchable (h : A.Flabby) : A.Patchable IsOpen := h

theorem Soft.patchable (h : A.Soft) : A.Patchable IsClosed := h

theorem Flabby.soft [ParacompactSpace X] [RegularSpace X] (h : A.Flabby) :
    A.Soft := fun i => (h i).soft

open Sheets Topology

namespace Patchable

section Low

variable (hp : Patches P) (ha : A.Patchable P) (hb : A.BoundedBelow)
  (hl : ∀ (x : X) k, k < i → Subsingleton ((A.stalk x).H k))

include hp ha hb hl

theorem kerExtends {k : ℤ} (e : k+1=j) (hk : k < i) :
    (A.sheets k).KerExtends P (fun x => (A.stalk x).d e) := by
  subst j
  obtain ⟨b, hb⟩ := hb
  by_cases hk' : b - 1 ≤ k
  · induction k, hk' using Int.leInduction with
    | base =>
      exact kerExtends_of_injective fun x _ _ _ => (hb x _ (by omega)).elim _ _
    | succ k hk' ih =>
      refine (ih (by omega)).next hp (A.d_map rfl) (fun _ h => ha k h) (fun x s => ?_)
      constructor
      · intro hs
        exact (Cx.exact_iff.mp (hl x _ hk) s hs).exists_d_eq rfl
      · rintro ⟨t, rfl⟩
        exact Cx.d_d ..
  · exact kerExtends_of_injective fun x _ _ _ => (hb x _ (by omega)).elim _ _

/-- A boundary section over an admissible set is bounded there by
the restriction of a global cochain. -/
theorem primitive (e : j+1=i) {W} (hw : P W) {s}
    (hs : (A.sheets i).On W s) (hd : ∀ x ∈ W, (A.stalk x).Bdry (s x)) :
    ∃ t, (A.sheets j).Global t ∧ ∀ x ∈ W, (A.stalk x).d e (t x) = s x := by
  obtain ⟨t, ht, ht'⟩ := (ha.kerExtends hp hb hl e (by omega)).lift hp
    (A.d_map e) hw hs (fun x hx => (hd x hx).exists_d_eq e)
  obtain ⟨u, hu, he⟩ := (ha j hw).on ht
  exact ⟨u, hu, fun x hx => by rw [he x hx]; exact ht' x hx⟩

theorem global_H_ext {a b : A.globalCx.H i}
    (he : ∀ x, (A.gEval x).H i a = (A.gEval x).H i b) : a = b := by
  rw [← sub_eq_zero]
  obtain ⟨s, hs, hcl⟩ := Cx.cl_surj (a - b)
  obtain ⟨t, ht, ht'⟩ := ha.primitive hp hb hl (sub_add_cancel i 1) hp.univ
    ((global_gEval s).on _) (by
      intro x _
      rw [← Cx.cl_eq_zero (hs.map _), ← Cx.Hom.H_cl _ hs, hcl, map_sub, he, sub_self])
  rw [← hcl, Cx.cl_eq_zero hs]
  exact ⟨mkGlobal _ t ht, section_ext fun x _ => ht' x trivial⟩

theorem global_H_exists (c : ∀ x : X, (A.stalk x).H i)
    (h : ∀ x, ∃ W ∈ 𝓝 x, ∃ s, (A.sheets i).On W s ∧
      ∀ y ∈ W, (A.stalk y).Cycle (s y) ∧ (A.stalk y).cl (s y) = c y) :
    ∃ a, ∀ x, (A.gEval x).H i a = c x := by
  let R (x : X) (v : (A.stalk x).E i) := (A.stalk x).Cycle v ∧ (A.stalk x).cl v = c x
  suffices ∃ s, (A.sheets i).On univ s ∧ ∀ x ∈ univ, R x (s x) by
    obtain ⟨s, hs, hs'⟩ := this
    let t : A.globalCx.E i := mkGlobal _ s (on_univ.mp hs)
    have ht : A.globalCx.Cycle t := section_ext fun x _ => (hs' x trivial).1
    exact ⟨A.globalCx.cl t, fun x => by rw [Cx.Hom.H_cl _ ht]; exact (hs' x trivial).2⟩
  refine hp.solve hp.univ R ?_ ?_
  · simpa only [mem_univ, inter_univ, true_implies] using h
  · intro U V _ _ hu hv s t hs ht hs' ht'
    obtain ⟨z, hz, he⟩ := ha.primitive hp hb hl (sub_add_cancel i 1) (hp.inter hu hv)
      ((hs.mono inter_subset_left).sub (ht.mono inter_subset_right)) (by
        intro x hx
        rw [Pi.sub_apply, ← Cx.cl_eq_cl (hs' x hx.1).1 (ht' x hx.2).1,
          (hs' x hx.1).2, (ht' x hx.2).2])
    refine ⟨_, (((A.d_map (sub_add_cancel i 1)).global hz).on V).add ht, fun x hx => ?_, fun x hx => ?_⟩
    · rw [Pi.add_apply]
      have hd := Cx.bdry_d (sub_add_cancel i 1) (z x)
      refine ⟨hd.cycle.add (ht' x hx).1, ?_⟩
      rw [Cx.cl_add hd.cycle (ht' x hx).1, (Cx.cl_eq_zero hd.cycle).mpr hd,
        zero_add, (ht' x hx).2]
    · rw [Pi.add_apply, he x hx, Pi.sub_apply, sub_add_cancel]

end Low

theorem global_H_trivial (hp : Patches P) (ha : A.Patchable P) (hb : A.BoundedBelow)
    (h : ∀ (x : X) k, k ≤ i → Subsingleton ((A.stalk x).H k)) :
    Subsingleton (A.globalCx.H i) :=
  ⟨fun _ _ => ha.global_H_ext hp hb (fun x k hk => h x k hk.le)
    (fun x => (h x i le_rfl).elim _ _)⟩

theorem global_acyclic (hp : Patches P) (ha : A.Patchable P) (hb : A.BoundedBelow)
    (h : ∀ x, (A.stalk x).Acyclic) :
    A.globalCx.Acyclic :=
  fun _ => ha.global_H_trivial hp hb (fun x k _ => h x k)

end Patchable

end CxSh

namespace Sheets

variable {A : X → Type*} {B : X → Type*}
  {a : TopSheets A} {b : TopSheets B} {W : Set X}

theorem Extends.prod (ha : a.Extends W) (hb : b.Extends W) :
    (a.prod b).Extends W := by
  intro s hs
  obtain ⟨t, ht, ht'⟩ := ha (((TopSite.subtype W).pull_map (map_fst a b)).global hs)
  obtain ⟨u, hu, hu'⟩ := hb (((TopSite.subtype W).pull_map (map_snd a b)).global hs)
  exact ⟨fun x => (t x, u x), fun V => (ht V).pair (hu V),
    fun x => Prod.ext (ht' x) (hu' x)⟩

end Sheets

namespace CxSh

variable {A : CxSh (TopSite X)} {B : CxSh (TopSite X)}

theorem Patchable.fiber (ha : A.Patchable P) (hb : B.Patchable P) (u : A.Hom B) :
    (fiber u).Patchable P :=
  fun i _ hw => (ha i hw).prod (hb _ hw)

abbrev Hom.onGlobal {S : Site} {A : CxSh S} {B : CxSh S} (u : A.Hom B) :
    A.globalCx ⟶ₖ B.globalCx :=
  u.onSection _

theorem Patchable.global_qiso (hp : Patches P)
    (ha : A.Patchable P) (hb : B.Patchable P)
    (ha' : A.BoundedBelow) (hb' : B.BoundedBelow)
    {u : A.Hom B} (h : u.Qiso) :
    u.onGlobal.Qiso :=
  fiber.acyclic_section_iff.mp ((ha.fiber hb u).global_acyclic hp (ha'.fiber hb')
    fun p => Cx.fiber.acyclic_iff.mpr (h p))

/-! ### Extension for Godement terms -/

open Function

variable {S : Site} {U : Sh S} {V : Sh S}

theorem res_coind_surj (F : S.pt → Cx) (f : U.Hom V)
    (hf : ∀ p, Injective (f p)) (i) :
    Surjective (((coind F).res f).f i) := by
  intro s
  choose t ht using fun p => (hf p).surjective_comp_right
    (fun x => (extractEval F U p x).f i s)
  obtain ⟨u, hu⟩ := (extractEval_bijective F V i).2 t
  exact ⟨u, extractEval_ext _ fun p x =>
    (congrFun (congrFun hu p) (f p x)).trans (congrFun (ht p) x)⟩

theorem res_step_surj (A : CxSh S) (n) (f : U.Hom V)
    (hf : ∀ p, Injective (f p)) (i) :
    Surjective (((A.step n).res f).f i) := by
  cases n with
  | zero => exact res_coind_surj A.stalk f hf i
  | succ n => exact res_coind_surj (A.step n).stalk f hf i

theorem res_god_surj (A : CxSh S) (f : U.Hom V)
    (hf : ∀ p, Injective (f p)) (i) :
    Surjective ((A.god.res f).f i) := by
  intro s
  have h : Surjective ((A.cosimp.res f).tot.f i) :=
    Cx.Tower.Hom.surjective_tot _ _ (fun n => A.res_step_surj n f hf _)
  obtain ⟨t, ht⟩ := h ((A.cochainUnpack U).f i s)
  obtain ⟨u, rfl⟩ := (A.cochainUnpack_bijective V i).2 t
  exact ⟨u, (A.cochainUnpack_bijective U i).1
    ((congrArg (fun g => g.f i u) (A.cochainUnpack_res f)).trans ht)⟩

end CxSh

namespace Sheets

variable {A : X → Type*} {a : TopSheets A}
  [∀ x, Nonempty (A x)]

theorem Flabby.global_hom (h : a.Flabby)
    {B : X → Type*} {b : TopSheets B} (hb : ∀ x, Subsingleton (B x)) (s : b.Hom a) :
    ∃ t, a.Global t ∧ ∀ x v, t x = s x v := by
  have (x : X) : ∃ z, ∀ v, z = s x v := by
    by_cases hx : Nonempty (B x)
    · exact ⟨s x hx.some, fun _ => congrArg _ ((hb x).elim _ _)⟩
    · exact ⟨Classical.ofNonempty, fun v => (hx ⟨v⟩).elim⟩
  choose t ht using this
  have he : a.RegOn {x | Nonempty (B x)} t := by
    rintro x ⟨v⟩
    obtain ⟨U, hx, u, hu, -⟩ := b.exists_good v
    exact ⟨U, hx.down, (s.map hu).congr fun y _ => (ht y _).symm⟩
  obtain ⟨g, hg, hg'⟩ := h.extend_regOn he
  exact ⟨g, hg, fun x v => (hg' x ⟨v⟩).trans (ht x v)⟩

theorem flabby_of_chart
    (h : ∀ (U : (TopSite X).Obj) (s : ((TopSite X).chart U).Hom a),
      ∃ t, a.Global t ∧ ∀ x v, t x = s x v) :
    a.Flabby := by
  refine flabby_of_regOn fun W ho s hs => ?_
  let U : (TopSite X).Obj := ⟨W, ho⟩
  obtain ⟨t, ht, he⟩ := h U ⟨_, (RegOn.good (U := U) hs).map⟩
  exact ⟨t, ht, fun x hx => he x ⟨hx⟩⟩

theorem Flabby.push {Y : Type} [TopologicalSpace Y]
    (h : a.Flabby) (f : Geom (TopSite X) (TopSite Y)) :
    (f.pushSheets a).Flabby := by
  obtain ⟨g, hg, -⟩ := (h isOpen_empty).on (on_empty (s := fun _ => Classical.ofNonempty))
  let : ∀ y, Nonempty (f.Push a y) := fun y => ⟨f.pushGlobal hg y ()⟩
  refine flabby_of_chart fun U s => ?_
  obtain ⟨t, ht, he⟩ := h.global_hom (fun _ => inferInstance)
    ((f.counit a).comp (f.pullHom s))
  refine ⟨_, (f.pushGlobal ht).isGlobal, ?_⟩
  let s' : ((TopSite Y).chart U).Hom (f.pushSheets a) :=
    ⟨fun y _ => f.pushGlobal ht y (), fun V _ _ => (f.pushGlobal ht).isGlobal V⟩
  have e : s' = s := f.push_ext fun x v => by
    refine Eq.trans ?_ (he x v)
    dsimp only [s', Geom.pushGlobal]
    rw [Geom.counit_transpose]
  exact fun y v => congrArg (fun s => s.app y v) e

theorem Flabby.eval_surj (h : a.Flabby) {x} (v : A x) :
    ∃ s, a.Global s ∧ s x = v := by
  obtain ⟨t, ht, rfl⟩ := a.exists_regAt v
  have hs : a.RegOn {x} t := by rintro y rfl; exact ht
  obtain ⟨s, hs, he⟩ := h.extend_regOn hs
  exact ⟨s, hs, he x rfl⟩

theorem Soft.eval_surj [T1Space X] (h : a.Soft) {x} (v : A x) :
    ∃ s, a.Global s ∧ s x = v := by
  obtain ⟨t, ht, rfl⟩ := a.exists_regAt v
  have hs : a.RegOn {x} t := by rintro y rfl; exact ht
  obtain ⟨s, hs, he⟩ := (h isClosed_singleton).regOn hs
  exact ⟨s, hs, he x rfl⟩

end Sheets

namespace CxSh

open Function Sheets

theorem flabby_god (A : CxSh (TopSite X)) : A.god.Flabby := by
  intro i
  refine flabby_of_chart fun U s => ?_
  let m : ((TopSite X).yon U).Hom (Sh.const _ Unit) :=
    ⟨fun _ _ => (), fun V _ _ => Sheets.global_const _ () V⟩
  obtain ⟨t, ht⟩ := A.res_god_surj m (by rintro _ ⟨⟩ ⟨⟩ _; rfl) i s
  exact ⟨_, global_gEval t, fun x v => congrArg (fun s => s.app x v) ht⟩

theorem patchable_god (A : CxSh (TopSite X)) (h : Patches P) :
    A.god.Patchable P := by
  cases h
  · exact A.flabby_god.patchable
  · exact A.flabby_god.soft.patchable

variable {A : CxSh (TopSite X)}

theorem Flabby.push {Y : Type} [TopologicalSpace Y]
    (h : A.Flabby) (f : Geom (TopSite X) (TopSite Y)) :
    (f.pushCx A).Flabby :=
  fun i => (h i).push f

theorem Flabby.gEval_surjective (h : A.Flabby) (x) (i) :
    Surjective ((A.gEval x).f i) := by
  intro v
  obtain ⟨s, hs, he⟩ := (h i).eval_surj v
  exact ⟨mkGlobal _ s hs, he⟩

theorem Soft.gEval_surjective [T1Space X] (h : A.Soft) (x) (i) :
    Surjective ((A.gEval x).f i) := by
  intro v
  obtain ⟨s, hs, he⟩ := (h i).eval_surj v
  exact ⟨mkGlobal _ s hs, he⟩

variable {B : CxSh (TopSite X)}

theorem Flabby.global_qiso (ha : A.Flabby) (hb : B.Flabby)
    (ha' : A.BoundedBelow) (hb' : B.BoundedBelow)
    {u : A.Hom B} (h : u.Qiso) : u.onGlobal.Qiso :=
  ha.patchable.global_qiso .opens hb.patchable ha' hb' h

theorem Soft.global_qiso [ParacompactSpace X] [RegularSpace X]
    (ha : A.Soft) (hb : B.Soft)
    (ha' : A.BoundedBelow) (hb' : B.BoundedBelow)
    {u : A.Hom B} (h : u.Qiso) : u.onGlobal.Qiso :=
  ha.patchable.global_qiso .closed hb.patchable ha' hb' h

end CxSh

end OAI.NumberTheory.Transcendence
