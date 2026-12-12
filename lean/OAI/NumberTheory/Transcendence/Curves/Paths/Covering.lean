module

import Mathlib.Topology.LocalAtTarget

public import Mathlib.Topology.Homotopy.Lifting
public import OAI.NumberTheory.Transcendence.Curves.Paths.ProPath

/-!
# Covering maps and monodromy

A few API additions to Mathlib's monodromy:

* Continuous lifts on a locally path connected domain are
  characterized by compatibility with monodromy.
* Coverings over such spaces embed fully faithfully into path actions.
  Also classification at a single fiber in the connected case.
* Lifting profinite paths to finite covers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Set Function Topology

namespace πpath
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

theorem map_congr (p : πpath x y) {f g : C(X,Y)} (h : ∀ a, f a = g a) :
    p.map f = (p.map g).cast (h x) (h y) := by
  have := ContinuousMap.ext h
  subst f
  simp

end πpath

/-- Fiber type. -/
abbrev Pfiber {E X : Type*} (f : E → X) (x : X) := ↥(f ⁻¹' {x})

namespace PathAction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X}
  {F : X → Type*} {G : X → Type*} {H : X → Type*} (T : PathAction F) (S : PathAction G)

/-- Morphism condition. -/
def Map (g : ∀ x, F x → G x) : Prop :=
  ∀ ⦃x y⦄ (p : πpath x y) (a : F x), S.act p (g x a) = g y (T.act p a)

/-- Fiberwise equivariant isomorphism. -/
@[ext] structure Iso where
  e (x : X) : F x ≃ G x
  commutes {x y : X} (p : πpath x y) (a : F x) : S.act p (e x a) = e y (T.act p a)

namespace Iso
variable {T S} {R : PathAction H}

def refl (T : PathAction F) : Iso T T where
  e _ := .refl _
  commutes _ _ := rfl

def symm (i : Iso T S) : Iso S T where
  e x := (i.e x).symm
  commutes {x y} p a := (i.e y).injective (by rw [← i.commutes]; simp)

def trans (i : Iso T S) (j : Iso S R) : Iso T R where
  e x := (i.e x).trans (j.e x)
  commutes p a := (j.commutes p _).trans (congrArg _ (i.commutes p a))

@[simp] theorem symm_e (i : Iso T S) (x) : i.symm.e x = (i.e x).symm := rfl

@[simp] theorem trans_e (i : Iso T S) (j : Iso S R) (x) :
    (i.trans j).e x = (i.e x).trans (j.e x) := rfl

end Iso

def rename (e : ∀ x, F x ≃ G x) : PathAction G where
  act {x y} p := (e x).symm.trans ((T.act p).trans (e y))
  act_trans := by simp

def renameIso (e : ∀ x, F x ≃ G x) : Iso T (T.rename e) where
  e := e
  commutes p a := by simp [rename]

def pull (f : C(Y,X)) : PathAction (fun y => F (f y)) where
  act p := T.act (p.map f)
  act_trans := by simp

section
variable [PathConnectedSpace X]

/-- An equivariant map at a single base point extends uniquely. -/
theorem map_of_loops (k : F x → G x)
    (hk : ∀ (p : πpath x x) a, S.act p (k a) = k (T.act p a)) :
    ∃! f, Map T S f ∧ f x = k := by
  let p (y : X) := ProPath.route (PathConnectedSpace.joined x y)
  let f y a := S.act (p y) (k (T.act (p y).symm a))
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro y z q a
    apply (S.act (p z).symm).injective
    unfold f
    rw [← act_trans, ← act_trans, hk]
    simp
  · simp [f, p]
  · rintro g ⟨hg,h⟩
    funext y a
    unfold f
    rw [← h, hg]
    simp

def isoOfLoops (e : F x ≃ G x)
    (he : ∀ (p : πpath x x) a, S.act p (e a) = e (T.act p a)) :
    {i : Iso T S // i.e x = e} :=
  let f := (map_of_loops T S e he).exists.choose
  have hf : Map T S f ∧ f x = e := (map_of_loops T S e he).exists.choose_spec
  have hb y : Bijective (f y) := by
    let p := ProPath.route (PathConnectedSpace.joined x y)
    have : f y = S.act p ∘ e ∘ T.act p.symm := by
      funext a; rw [Function.comp_apply, Function.comp_apply, ← hf.2, hf.1]; simp
    rw [this]
    exact (S.act p).bijective.comp (e.bijective.comp (T.act p.symm).bijective)
  ⟨⟨fun y => Equiv.ofBijective _ (hb y), fun p a => hf.1 p a⟩, Equiv.ext (congrFun hf.2)⟩

end

end PathAction

namespace Covering

variable {E D X Y : Type*}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} (hp : IsCoveringMap p) {x y : X}

def action : PathAction (Pfiber p) :=
  PathAction.ofFunctor hp.monodromyFunctor

@[simp] theorem act (γ : πpath x y) (a : Pfiber p x) :
    (action hp).act γ a = hp.monodromy γ a := rfl

theorem monodromy_eq_iff (γ : πpath x y) (a : Pfiber p x) (b : Pfiber p y) :
    hp.monodromy γ a = b ↔
      ∃ Γ : πpath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  refine ⟨?_, fun ⟨Γ,h⟩ => hp.monodromy_eq_of_map_eq Γ h⟩
  rintro rfl
  exact ⟨_, hp.map_liftPathQuotient ..⟩

theorem monodromy_lift (f : C(Y,X)) (g : Y → E) (hc : Continuous g)
    (h : ∀ y, p (g y) = f y) {u v : Y} (γ : πpath u v) :
    hp.monodromy (γ.map f) ⟨g u,h u⟩ = ⟨g v,h v⟩ := by
  exact hp.monodromy_eq_of_map_eq (γ.map ⟨g,hc⟩)
    (Path.Homotopic.Quotient.map_comp.symm.trans (πpath.map_congr _ h))

theorem continuous_lift_iff [LocallyPathConnectedSpace Y]
    (f : C(Y,X)) (g : Y → E) (h : ∀ y, p (g y) = f y) :
    Continuous g ↔ ∀ ⦃u v : Y⦄ (γ : πpath u v),
      hp.monodromy (γ.map f) ⟨g u,h u⟩ = ⟨g v,h v⟩ := by
  refine ⟨fun hc _ _ => monodromy_lift hp f g hc h, fun hg =>
    continuous_iff_continuousAt.mpr fun u => ?_⟩
  obtain ⟨e,hu,rfl⟩ := hp.isLocalHomeomorph (g u)
  obtain ⟨s,⟨hs,hc⟩,hsub⟩ := (LocallyPathConnectedSpace.path_connected_basis u).mem_iff.mp
    ((e.open_target.preimage f.continuous).mem_nhds (show f u ∈ _ from h u ▸ e.map_source hu))
  have : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hc
  let i : C(s,Y) := ⟨_,continuous_subtype_val⟩
  let a : s := ⟨u,mem_of_mem_nhds hs⟩
  let k := e.symm ∘ f
  have hk : ContinuousOn k s := e.continuousOn_symm.comp f.continuous.continuousOn hsub
  have hk' (v : s) : e (k v) = (f.comp i) v := e.right_inv (hsub v.property)
  have he : (⟨k a,hk' a⟩ : Pfiber e ((f.comp i) a)) = ⟨g a,h a⟩ := by
    exact Subtype.ext (show e.symm (f u) = g u by rw [← h, e.left_inv hu])
  refine (hk.congr ?_).continuousAt hs
  intro v hv
  let γ := ProPath.route (PathConnectedSpace.joined a ⟨v,hv⟩)
  have hl := monodromy_lift hp _ _ hk.domRestrict hk' γ
  erw [he, Path.Homotopic.Quotient.map_comp] at hl
  exact congrArg Subtype.val ((hg (γ.map i)).symm.trans hl)

theorem locallyPath_of_localHomeomorph [LocallyPathConnectedSpace X]
    (hl : IsLocalHomeomorph p) : LocallyPathConnectedSpace E := by
  refine ⟨fun a => ⟨fun s => ⟨fun hs => ?_,
    fun ⟨_,⟨ht,_⟩,h⟩ => Filter.mem_of_superset ht h⟩⟩⟩
  obtain ⟨e,ha,rfl⟩ := hl a
  have hmap := e.symm.map_nhds_eq (e.map_source ha)
  rw [e.left_inv ha] at hmap
  rw [← hmap, Filter.mem_map] at hs
  obtain ⟨t,⟨ht,hc⟩,hsub⟩ := (LocallyPathConnectedSpace.path_connected_basis _).mem_iff.mp
    (Filter.inter_mem hs (e.open_target.mem_nhds (e.map_source ha)))
  refine ⟨e.symm '' t, ⟨?_, hc.image' (e.continuousOn_symm.mono (subset_inter_iff.mp hsub).2)⟩,
    image_subset_iff.mpr (subset_inter_iff.mp hsub).1⟩
  rw [← hmap]
  exact Filter.image_mem_map ht

include hp in
theorem locallyPath [LocallyPathConnectedSpace X] : LocallyPathConnectedSpace E :=
  locallyPath_of_localHomeomorph hp.isLocalHomeomorph

section
variable {q : D → Y} (hq : IsCoveringMap q)

/-- Induced map on fibers in a square. -/
def fiberMap {f : X → Y} {g : E → D} (h : ∀ a, q (g a) = f (p a))
    (x : X) (a : Pfiber p x) : Pfiber q (f x) :=
  ⟨g a, (h _).trans (congrArg f a.property)⟩

theorem monodromy_natural (f : C(X,Y)) {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = f (p a))
    (γ : πpath x y) (a : Pfiber p x) :
    hq.monodromy (γ.map f) (fiberMap h x a) =
      fiberMap h y (hp.monodromy γ a) := by
  let Γ := hp.liftPathQuotient γ a
  apply hq.monodromy_eq_of_map_eq (Γ.map ⟨g,hc⟩)
  erw [← Path.Homotopic.Quotient.map_comp, πpath.map_congr Γ
    (f := (ContinuousMap.mk q hq.continuous).comp ⟨g,hc⟩)
    (g := f.comp ⟨p,hp.continuous⟩) h, Path.Homotopic.Quotient.map_comp,
    hp.map_liftPathQuotient γ a]
  erw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast]
  rfl

theorem map_fiberMap (f : C(X,Y)) {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = f (p a)) :
    (action hp).Map ((action hq).pull f) (fiberMap h) :=
  fun _ _ => monodromy_natural hp hq f hc h

/-- Family of fiber maps to total-space map. -/
def total {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x)) (a : E) : D :=
  g (p a) ⟨a,rfl⟩

omit [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] in
theorem total_proj {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (a : E) : q (total g a) = f (p a) :=
  (g (p a) ⟨a,rfl⟩).property

omit [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] in
theorem total_apply {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (a : Pfiber p x) : total g a = (g x a).val := by
  obtain ⟨a,ha⟩ := a
  change p a = x at ha
  subst x
  rfl

/-- Full faithfulness (also across a map of bases). -/
theorem continuous_total [LocallyPathConnectedSpace X]
    (f : C(X,Y)) (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (h : (action hp).Map ((action hq).pull f) g) :
    Continuous (total g) := by
  have := locallyPath hp
  refine (continuous_lift_iff hq (f.comp ⟨p,hp.continuous⟩) _ (total_proj g)).mpr
    (fun {a b} Γ => ?_)
  rw [Path.Homotopic.Quotient.map_comp]
  exact (h _ ⟨a,rfl⟩).trans (congrArg _ (hp.monodromy_map Γ))

end

section
variable {q : D → X} (hq : IsCoveringMap q)

/-- Induced map on fibers over a fixed base. -/
def fiberOver {g : E → D} (h : ∀ a, q (g a) = p a)
    (x : X) : Pfiber p x → Pfiber q x :=
  fiberMap (f := id) h x

theorem map_fiberOver {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = p a) :
    (action hp).Map (action hq) (fiberOver h) := by
  intro x y γ a
  have := monodromy_natural hp hq (.id X) hc h γ a
  rw [πpath.map_id] at this
  exact this

def isoFiberOver (g : E ≃ₜ D) (h : ∀ a, q (g a) = p a) :
    (action hp).Iso (action hq) where
  e x := g.toEquiv.subtypeEquiv (fun a => by simp [h])
  commutes γ a := map_fiberOver hp hq g.continuous h γ a

variable [LocallyPathConnectedSpace X]

theorem exists_continuous (g : ∀ x, Pfiber p x → Pfiber q x)
    (h : (action hp).Map (action hq) g) :
    ∃ f : E → D, Continuous f ∧ (∀ a, q (f a) = p a) ∧
      ∀ x (a : Pfiber p x), f a = (g x a).val := by
  refine ⟨total (f := id) g, continuous_total hp hq (.id X) g ?_,
    total_proj (f := id) g, fun _ => total_apply (f := id) g⟩
  intro x y γ a
  change (action hq).act (γ.map (.id X)) _ = _
  rw [πpath.map_id]
  exact h γ a

theorem exists_homeo (i : (action hp).Iso (action hq)) :
    ∃ f : E ≃ₜ D, (∀ a, q (f a) = p a) ∧
      ∀ x (a : Pfiber p x), f a = (i.e x a).val := by
  obtain ⟨f,cf,hf,ef⟩ := exists_continuous hp hq (fun x => i.e x) (fun _ _ => i.commutes)
  obtain ⟨g,cg,_,eg⟩ := exists_continuous hq hp (fun x => i.symm.e x)
    (fun _ _ => i.symm.commutes)
  refine ⟨⟨⟨f,g,?_,?_⟩,cf,cg⟩,hf,ef⟩
  · intro a
    rw [show f a = _ from ef (p a) ⟨a,rfl⟩, eg]
    simp
  · intro b
    rw [show g b = _ from eg (q b) ⟨b,rfl⟩, ef]
    simp

theorem exists_continuous_loops [PathConnectedSpace X]
    (k : Pfiber p x → Pfiber q x)
    (hk : ∀ (γ : πpath x x) a, hq.monodromy γ (k a) = k (hp.monodromy γ a)) :
    ∃ f : E → D, Continuous f ∧ (∀ a, q (f a) = p a) ∧
      ∀ a : Pfiber p x, f a = (k a).val := by
  obtain ⟨g,⟨hg,rfl⟩,_⟩ := PathAction.map_of_loops (action hp) (action hq) k hk
  obtain ⟨f, cf, hf, ef⟩ := exists_continuous hp hq g hg
  exact ⟨f, cf, hf, ef x⟩

theorem exists_homeo_loops [PathConnectedSpace X]
    (e : Pfiber p x ≃ Pfiber q x)
    (he : ∀ (γ : πpath x x) a, hq.monodromy γ (e a) = e (hp.monodromy γ a)) :
    ∃ f : E ≃ₜ D, (∀ a, q (f a) = p a) ∧ ∀ a : Pfiber p x, f a = (e a).val := by
  obtain ⟨i,rfl⟩ := PathAction.isoOfLoops (action hp) (action hq) e he
  obtain ⟨f,hf,ef⟩ := exists_homeo hp hq i
  exact ⟨f,hf,ef x⟩

end

theorem exists_monodromy_eq (a : Pfiber p x) (b : Pfiber p y) :
    (∃ γ, hp.monodromy γ a = b) ↔ Joined a.val b.val := by
  simp only [monodromy_eq_iff]
  constructor
  · rintro ⟨γ,Γ,_⟩
    exact ProPath.joined_path Γ
  · intro h
    let Γ := ProPath.route h
    refine ⟨(Γ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm, Γ, ?_⟩
    erw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]

theorem connected_iff [LocallyPathConnectedSpace X] :
    ConnectedSpace E ↔ (∃ x, Nonempty (Pfiber p x)) ∧
      ∀ (x y : X) (a : Pfiber p x) (b : Pfiber p y), ∃ γ, hp.monodromy γ a = b := by
  have := locallyPath hp
  simp only [exists_monodromy_eq]
  constructor
  · intro h
    have : PathConnectedSpace E := .of_locallyPathConnectedSpace
    obtain ⟨a⟩ := h.toNonempty
    exact ⟨⟨_, ⟨⟨a,rfl⟩⟩⟩, fun _ _ _ _ => PathConnectedSpace.joined _ _⟩
  · rintro ⟨⟨x,⟨a⟩⟩,h⟩
    have : PathConnectedSpace E := ⟨⟨a⟩, fun b c => h _ _ ⟨b,rfl⟩ ⟨c,rfl⟩⟩
    infer_instance

end Covering

/-! ## Profinite lifting through finite covers -/

universe u
variable {E D X Y : Type u}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {x y : X}

namespace PathAction

variable {F : X → Type u} {G : Y → Type u}
  {T : PathAction F} {S : PathAction G}

theorem Map.proAct_pull {f : C(X,Y)} {g : ∀ x, F x → G (f x)}
    (h : T.Map (S.pull f) g) [Finite (F x)] [Finite (G (f x))]
    (p : ProPath x y) (a : F x) :
    S.proAct (p.map f) (g x a) = g y (T.proAct p a) := by
  induction p using ProPath.induction
  · let : TopologicalSpace (G (f y)) := ⊥
    have : DiscreteTopology (G (f y)) := ⟨rfl⟩
    exact isClosed_eq ((S.lc _).continuous.comp (ProPath.continuous_map f))
      ((T.lc a).comp (g y)).continuous
  · rw [ProPath.map_of, proAct_of, proAct_of]
    exact h _ _

variable {H : X → Type u} {R : PathAction H} [Finite (F x)] [Finite (H x)]

theorem Map.proAct {g : ∀ x, F x → H x} (h : T.Map R g)
    (p : ProPath x y) (a : F x) :
    R.proAct p (g x a) = g y (T.proAct p a) := by
  induction p using ProPath.induction
  · let : TopologicalSpace (H y) := ⊥
    have : DiscreteTopology (H y) := ⟨rfl⟩
    exact isClosed_eq (R.lc _).continuous ((T.lc a).comp (g y)).continuous
  · rw [proAct_of, proAct_of]
    exact h _ _

theorem Iso.proAct (i : Iso T R) (p : ProPath x y) (a : F x) :
    R.proAct p (i.e x a) = i.e y (T.proAct p a) :=
  Map.proAct (g := fun x => i.e x) (fun _ _ => i.commutes) p a

end PathAction

namespace Covering

variable {p : E → X} (hp : IsCoveringMap p)

/-- Profinite paths lift through finite covers with the same
criterion as ordinary paths. -/
theorem proAct_eq_iff [Finite (Pfiber p x)] (γ : ProPath x y)
    (a : Pfiber p x) (b : Pfiber p y) :
    (action hp).proAct γ a = b ↔
      ∃ Γ : ProPath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  constructor
  · induction γ using ProPath.induction
    · erw [show {γ | (action hp).proAct γ a = b → _} =
          {γ | (action hp).proAct γ a ≠ b} ∪
          {γ | γ.cast a.property b.property ∈
            Set.range (ProPath.map ⟨p,hp.continuous⟩)} from
            Set.ext fun _ => imp_iff_not_or]
      exact ((action hp).lc a {b}).isClosed_compl.union
        ((isCompact_range (ProPath.continuous_map _)).isClosed.preimage (ProPath.continuous_cast _ _))
    · intro h
      rw [PathAction.proAct_of, act, monodromy_eq_iff] at h
      obtain ⟨Γ,h⟩ := h
      refine ⟨.of Γ, ?_⟩
      rw [ProPath.map_of, h]
      erw [ProPath.of_cast]
  · rintro ⟨Γ,h⟩
    have hγ : γ = (Γ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm := by
      rw [h]
      erw [ProPath.cast_cast, ProPath.cast_rfl]
    suffices hLift : ∀ Δ : ProPath a.val b.val,
        (action hp).proAct ((Δ.map ⟨p, hp.continuous⟩).cast a.property.symm b.property.symm) a = b by
      rw [hγ]
      exact hLift Γ
    clear h hγ Γ γ
    intro Γ
    induction Γ using ProPath.induction
    · exact (((action hp).lc a).comp_continuous
        ((ProPath.continuous_cast a.property.symm b.property.symm).comp
          (ProPath.continuous_map (x := a.val) (y := b.val) ⟨p, hp.continuous⟩))).isClosed_fiber b
    · rw [ProPath.map_of, ← ProPath.of_cast, PathAction.proAct_of, act, monodromy_eq_iff]
      rename_i Γ
      refine ⟨Γ, ?_⟩
      erw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]

/-! Uniqueness via induced action. -/

section
variable {F : E → Type u} (T : PathAction F)

/-- Fibers for induced action. -/
abbrev IndFiber (p : E → X) (F : E → Type u) (x : X) := Σ a : Pfiber p x, F a

def indMap (γ : πpath x y) (b : IndFiber p F x) : IndFiber p F y :=
  ⟨hp.monodromy γ b.1, T.act (hp.liftPathQuotient γ b.1) b.2⟩

theorem indMap_eq {γ : πpath x y} {a : Pfiber p x} {b : Pfiber p y}
    (Γ : πpath a.val b.val)
    (h : Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property)
    (i : F a) : indMap hp T γ ⟨a,i⟩ = ⟨b,T.act Γ i⟩ := by
  have := hp.monodromy_eq_of_map_eq Γ h
  subst b
  have h' : Γ = hp.liftPathQuotient γ a :=
    hp.injective_path_homotopic_map _ _ (h.trans (hp.map_liftPathQuotient ..).symm)
  subst Γ
  rfl

@[simp] theorem indMap_refl (b : IndFiber p F x) :
    indMap hp T (.refl x) b = b := by
  obtain ⟨⟨a,h⟩,i⟩ := b
  change p a = x at h
  subst x
  simpa using indMap_eq hp T (a := ⟨a,rfl⟩) (b := ⟨a,rfl⟩)
    (γ := .refl _) (.refl a) rfl i

theorem indMap_trans {z : X} (γ : πpath x y) (δ : πpath y z) (b : IndFiber p F x) :
    indMap hp T (γ.trans δ) b = indMap hp T δ (indMap hp T γ b) := by
  obtain ⟨a,i⟩ := b
  rw [indMap_eq hp T
    ((hp.liftPathQuotient γ a).trans (hp.liftPathQuotient δ (hp.monodromy γ a))) _ i,
    T.act_trans]
  · rfl
  · rw [πpath.map_trans, hp.map_liftPathQuotient, hp.map_liftPathQuotient]
    erw [← πpath.cast_trans]

/-- Induced path action. -/
def induced : PathAction (IndFiber p F) where
  act γ :=
    { toFun := indMap hp T γ
      invFun := indMap hp T γ.symm
      left_inv _ := by simp [← indMap_trans]
      right_inv _ := by simp [← indMap_trans] }
  act_trans := indMap_trans hp T

theorem map_induced : T.Map ((induced hp T).pull ⟨p,hp.continuous⟩)
    (fun a i => ⟨⟨a,rfl⟩,i⟩) :=
  fun a b γ => indMap_eq hp T (γ := γ.map ⟨p,hp.continuous⟩) (a := ⟨a,rfl⟩) (b := ⟨b,rfl⟩) γ (by simp)

theorem proAct_induced {a b : E} [Finite (Pfiber p (p a))] [∀ a, Finite (F a)]
    (Γ : ProPath a b) (i : F a) :
    (induced hp T).proAct (Γ.map ⟨p,hp.continuous⟩) ⟨⟨a,rfl⟩,i⟩ =
      ⟨⟨b,rfl⟩,T.proAct Γ i⟩ :=
  (map_induced hp T).proAct_pull _ _

end

theorem proMap_injective (a b : E) [Finite (Pfiber p (p a))] :
    Injective (ProPath.map ⟨p,hp.continuous⟩ : ProPath a b → _) := by
  intro γ δ h
  apply ProPath.ext
  intro A hA T i
  have e := proAct_induced hp T γ i
  rw [h, proAct_induced] at e
  exact congrArg (fun b : IndFiber p (fun _ => A) (p b) => b.2) e.symm

theorem proAct_eq_iff_unique [Finite (Pfiber p x)] (γ : ProPath x y)
    (a : Pfiber p x) (b : Pfiber p y) :
    (action hp).proAct γ a = b ↔
      ∃! Γ : ProPath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  have : Finite (Pfiber p (p a)) := by rw [show p a = x from a.property]; infer_instance
  rw [proAct_eq_iff]
  exact ⟨fun ⟨Γ,h⟩ => ⟨Γ,h, fun _ h' => proMap_injective hp _ _ (h'.trans h.symm)⟩,
    ExistsUnique.exists⟩

include hp in
theorem t2Space [T2Space X] : T2Space E := by
  constructor
  intro a b h
  by_cases he : p a = p b
  · exact hp.isSeparatedMap a b he h
  obtain ⟨s, t, hs, ht, ha, hb, hd⟩ := t2_separation he
  exact ⟨_, _, hs.preimage hp.continuous, ht.preimage hp.continuous, ha, hb, hd.preimage _⟩

end Covering

/-- Finite-fiber covering map. -/
structure FinCovering (p : E → X) : Prop where
  covering : IsCoveringMap p
  finite_fiber (x : X) : (p ⁻¹' {x}).Finite

namespace FinCovering
open TopologicalSpace

variable {p : E → X} (h : FinCovering p)
include h

theorem finite (x : X) : Finite (Pfiber p x) := h.finite_fiber _

theorem proper : IsProperMap p := by
  have hl (x : X) : ∃ s : Opens X, x ∈ s ∧ IsClosedMap ((s : Set X).restrictPreimage p) := by
    have : Finite (p ⁻¹' {x}) := h.finite x
    obtain ⟨_,s,hx,ho,_,e,he⟩ := h.covering x
    refine ⟨⟨s,ho⟩,hx, ?_⟩
    have hh : s.restrictPreimage p = Prod.fst ∘ e := funext fun a => Subtype.ext (he a).symm
    exact hh ▸ isClosedMap_fst_of_compactSpace.comp e.isClosedMap
  choose s hs hc using hl
  have hu : IsOpenCover s := .mk (top_unique fun x _ => le_iSup s x (hs x))
  exact isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨h.covering.continuous, hu.isClosedMap_iff_restrictPreimage.mpr hc,
     fun x => (h.finite_fiber x).isCompact⟩

omit h in
theorem of_proper [T2Space E] (hp : IsProperMap p) (hl : IsLocalHomeomorph p) :
    FinCovering p := by
  have he (a) : ∃ e : OpenPartialHomeomorph E X, a ∈ e.source ∧ (e : E → X) = p := by
    obtain ⟨e,ha,h⟩ := hl a
    exact ⟨e,ha,h.symm⟩
  have hf x : (p ⁻¹' {x}).Finite :=
    (hp.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph p Subset.rfl (fun a _ => he a))
  exact ⟨fun x => hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph (hf x)
    (fun a _ => he a), hf⟩

theorem comp [T2Space X] {q : D → E} (k : FinCovering q) :
    FinCovering (p ∘ q) :=
  have := Covering.t2Space h.covering
  have := Covering.t2Space k.covering
  of_proper (h.proper.comp k.proper) (h.covering.isLocalHomeomorph.comp k.covering.isLocalHomeomorph)

theorem of_comp [T2Space X] {q : D → E} (hc : Continuous q) (k : FinCovering (p ∘ q)) :
    FinCovering q :=
  have := Covering.t2Space h.covering
  have := Covering.t2Space k.covering
  of_proper (isProperMap_of_comp_of_t2 hc h.covering.continuous k.proper)
    (k.covering.isLocalHomeomorph.of_comp h.covering.isLocalHomeomorph hc)

omit h in
theorem subtype [T2Space X] {s : Set X} (hs : IsClopen s) :
    FinCovering (Subtype.val : s → X) :=
  of_proper hs.isClosed.isClosedEmbedding_subtypeVal.isProperMap
    hs.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph

theorem restrictPreimage (s : Set X) : FinCovering (s.restrictPreimage p) where
  covering := h.covering.restrictPreimage s
  finite_fiber x := ((h.finite_fiber x).preimage Subtype.val_injective.injOn).subset
    (fun _ h => congrArg Subtype.val h)

end FinCovering

namespace Covering

variable {p : E → X} (hp : IsCoveringMap p)

section
variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]

theorem covering_fst : IsCoveringMap (Prod.fst : X × A → X) := by
  intro x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := A)
  let e : ((Prod.fst : X × A → X) ⁻¹' univ) ≃ₜ ↥(univ : Set X) × A :=
    { toFun := fun a => (⟨a.val.1,trivial⟩,a.val.2)
      invFun := fun a => ⟨(a.1,a.2),trivial⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨inferInstance,univ,trivial,isOpen_univ,isOpen_univ,e,fun _ => rfl⟩

theorem monodromy_fst (γ : πpath x y) (a : A) :
    (covering_fst A).monodromy γ ⟨(x,a),rfl⟩ = ⟨(y,a),rfl⟩ := by
  simpa using monodromy_lift (covering_fst A) (.id X) (·,a) (by fun_prop) (fun _ => rfl) γ

end

theorem trivial_of_monodromy [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) (h : ∀ (γ : πpath x x) (a : Pfiber p x), hp.monodromy γ a = a) :
    ∃ e : E ≃ₜ (X × Pfiber p x), ∀ a, (e a).1 = p a := by
  have := (hp x).discreteTopology_fiber
  let e : Pfiber p x ≃ Pfiber (Prod.fst : X × Pfiber p x → X) x :=
    { toFun := fun a => ⟨(x,a),rfl⟩
      invFun := fun a => a.val.2
      left_inv _ := rfl
      right_inv a := Subtype.ext (Prod.ext a.property.symm rfl) }
  obtain ⟨f,hf,_⟩ := exists_homeo_loops hp (covering_fst _) e (fun γ a => by
    rw [h]
    exact monodromy_fst _ γ a)
  exact ⟨f,hf⟩

include hp in
theorem trivial_of_simplyConnected [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) : ∃ e : E ≃ₜ (X × Pfiber p x), ∀ a, (e a).1 = p a :=
  trivial_of_monodromy hp x (fun γ a => by
    rw [Subsingleton.elim γ (.refl x), hp.monodromy_refl]; rfl)

end Covering

end OAI.NumberTheory.Transcendence.Curves
