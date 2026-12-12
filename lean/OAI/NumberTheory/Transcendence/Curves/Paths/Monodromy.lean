module

import OAI.NumberTheory.Transcendence.Curves.Cover.Tame

public import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
public import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
public import OAI.NumberTheory.Transcendence.Curves.RCost.Split

/-!
# Monodromy on finite covers of a punctured line

We specialize covering path actions and lifting to `Cover`s, using
`Cover.Fiber` systematically. For algebraically closed base
the full faithfulness of covering monodromy extends, via
Riemann existence, to algebraic covers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Set Function Filter Topology

variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)

abbrev projC : C(A.Pt ι, U (L.poles ι)) := ⟨_, A.continuous_proj ι⟩

def pathAction : PathAction (fun x : U (L.poles ι) => A.Fiber ι x) :=
  (Covering.action (A.isCoveringMap ι)).rename (A.projFiber ι)

def pathActionIso :
    (Covering.action (A.isCoveringMap ι)).Iso (A.pathAction ι) :=
  (Covering.action (A.isCoveringMap ι)).renameIso (A.projFiber ι)

variable {ι} {x y w : U (L.poles ι)}

/-- Monodromy. -/
def monodromy (γ : πpath x y) : A.Fiber ι x ≃ A.Fiber ι y :=
  (A.pathAction ι).act γ

@[simp] theorem monodromy_trans (γ : πpath x y) (δ : πpath y w) (a : A.Fiber ι x) :
    A.monodromy (γ.trans δ) a = A.monodromy δ (A.monodromy γ a) :=
  (A.pathAction ι).act_trans γ δ a

@[simp] theorem monodromy_refl (x : U (L.poles ι)) :
    A.monodromy (.refl x) = .refl _ :=
  (A.pathAction ι).act_refl x

@[simp] theorem monodromy_symm (γ : πpath x y) :
    A.monodromy γ.symm = (A.monodromy γ).symm :=
  (A.pathAction ι).act_symm γ

theorem proj_eq (a : A.Fiber ι x) : A.proj ι a.val = x :=
  Subtype.ext a.property

theorem monodromy_eq_iff (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y) :
    A.monodromy γ a = b ↔ ∃ Γ : πpath a.val b.val,
      Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b) := by
  rw [← (A.projFiber ι y).symm.injective.eq_iff]
  exact Covering.monodromy_eq_iff (A.isCoveringMap ι) _
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)

def lift (γ : πpath x y) (a : A.Fiber ι x) :
    πpath a.val (A.monodromy γ a).val :=
  (A.isCoveringMap ι).liftPathQuotient γ ((A.projFiber ι x).symm a)

theorem proj_map_injective {a b : A.Pt ι} :
    Injective ((·.map (A.projC ι)) : πpath a b → _) :=
  (A.isCoveringMap ι).injective_path_homotopic_map _ _

theorem proj_lift (γ : πpath x y) (a : A.Fiber ι x) :
    (A.lift γ a).map (A.projC ι) =
      γ.cast (A.proj_eq a) (A.proj_eq (A.monodromy γ a)) :=
  (A.isCoveringMap ι).map_liftPathQuotient γ ((A.projFiber ι x).symm a)

theorem monodromy_eq (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : πpath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.monodromy γ a = b :=
  (A.monodromy_eq_iff γ a b).mpr ⟨Γ,h⟩

theorem lift_unique (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : πpath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.lift γ a = Γ.cast rfl (congrArg _ (A.monodromy_eq γ a b Γ h)) := by
  apply A.proj_map_injective
  beta_reduce
  rw [proj_lift, Path.Homotopic.Quotient.map_cast, h, Path.Homotopic.Quotient.cast_cast]

theorem lift_trans (γ : πpath x y) (δ : πpath y w) (a : A.Fiber ι x) :
    A.lift (γ.trans δ) a =
      ((A.lift γ a).trans (A.lift δ (A.monodromy γ a))).cast rfl
        (congrArg _ (A.monodromy_trans γ δ a)) := by
  refine A.lift_unique _ a _ _ ?_
  rw [πpath.map_trans, proj_lift, proj_lift, ← πpath.cast_trans]

theorem lift_refl (x : U (L.poles ι)) (a : A.Fiber ι x) :
    A.lift (.refl x) a = (Path.Homotopic.Quotient.refl a.val).cast rfl (by simp) := by
  refine A.lift_unique _ a a _ ?_
  have e {x y : U (L.poles ι)} (h : y = x) :
      (Path.Homotopic.Quotient.refl x).cast h h = .refl y := by subst x; simp
  rw [e]; simp

theorem lift_symm (γ : πpath x y) (a : A.Fiber ι x) :
    A.lift γ.symm (A.monodromy γ a) = (A.lift γ a).symm.cast rfl (by simp) := by
  refine A.lift_unique _ _ a _ ?_
  rw [πpath.map_symm, proj_lift, πpath.cast_symm]

def liftPath (γ : Path x y) (a : A.Fiber ι x) :
    Path a.val (A.monodromy (.mk γ) a).val where
  toContinuousMap := (A.isCoveringMap ι).liftPath γ.toContinuousMap a.val
    (γ.source.trans (A.proj_eq a).symm)
  source' := (A.isCoveringMap ι).liftPath_zero ..
  target' := rfl

@[simp] theorem proj_liftPath (γ : Path x y) (a : A.Fiber ι x) (t) :
    A.proj ι (A.liftPath γ a t) = γ t :=
  congrFun ((A.isCoveringMap ι).liftPath_lifts γ.toContinuousMap a.val
    (γ.source.trans (A.proj_eq a).symm)) t

theorem monodromy_lift (γ : Path x y) (a : A.Fiber ι x) :
    ∃ q : Path a.val (A.monodromy (.mk γ) a).val, ∀ t, A.proj ι (q t) = γ t :=
  ⟨_,A.proj_liftPath γ a⟩

theorem lift_mk (γ : Path x y) (a : A.Fiber ι x) :
    A.lift (.mk γ) a = .mk (A.liftPath γ a) := by
  apply A.proj_map_injective
  beta_reduce
  rw [proj_lift]
  apply congrArg Path.Homotopic.Quotient.mk
  ext t : 2
  exact (A.proj_liftPath γ a t).symm

/-! ## Profinite version -/

def proMonodromy (γ : ProPath x y) : A.Fiber ι x ≃ A.Fiber ι y :=
  (A.pathAction ι).proAct γ

@[simp] theorem proMonodromy_trans (γ : ProPath x y) (δ : ProPath y w) (a : A.Fiber ι x) :
    A.proMonodromy (γ.trans δ) a = A.proMonodromy δ (A.proMonodromy γ a) :=
  (A.pathAction ι).proAct_trans γ δ a

@[simp] theorem proMonodromy_refl (x : U (L.poles ι)) :
    A.proMonodromy (.refl x) = .refl _ :=
  (A.pathAction ι).proAct_refl

@[simp] theorem proMonodromy_symm (γ : ProPath x y) :
    A.proMonodromy γ.symm = (A.proMonodromy γ).symm :=
  (A.pathAction ι).proAct_symm γ


theorem proMonodromy_eq_iff (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y) :
    A.proMonodromy γ a = b ↔ ∃ Γ : ProPath a.val b.val,
      Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b) := by
  rw [← (A.projFiber ι y).symm.injective.eq_iff]
  have : Finite (Pfiber (A.proj ι) x) := (A.proj_finCovering ι).finite x
  change ((A.pathActionIso ι).symm.e y) ((A.pathAction ι).proAct _ _) = _ ↔ _
  rw [← (A.pathActionIso ι).symm.proAct]
  exact Covering.proAct_eq_iff (A.isCoveringMap ι) _
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)

def proLift (γ : ProPath x y) (a : A.Fiber ι x) :
    ProPath a.val (A.proMonodromy γ a).val :=
  ((A.proMonodromy_eq_iff γ a _).mp rfl).choose

theorem proj_proMap_injective {a b : A.Pt ι} :
    Injective ((·.map (A.projC ι)) : ProPath a b → _) :=
  have : Finite (Pfiber (A.proj ι) (A.proj ι a)) := (A.proj_finCovering ι).finite _
  Covering.proMap_injective (A.isCoveringMap ι) _ _

theorem proj_proLift (γ : ProPath x y) (a : A.Fiber ι x) :
    (A.proLift γ a).map (A.projC ι) =
      γ.cast (A.proj_eq a) (A.proj_eq (A.proMonodromy γ a)) :=
  ((A.proMonodromy_eq_iff γ a _).mp rfl).choose_spec

theorem proMonodromy_eq (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : ProPath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.proMonodromy γ a = b :=
  (A.proMonodromy_eq_iff γ a b).mpr ⟨Γ,h⟩

theorem proLift_unique (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : ProPath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.proLift γ a = Γ.cast rfl (congrArg _ (A.proMonodromy_eq γ a b Γ h)) := by
  apply A.proj_proMap_injective
  beta_reduce
  rw [proj_proLift, ProPath.map_cast, h, ProPath.cast_cast]

theorem proLift_trans (γ : ProPath x y) (δ : ProPath y w) (a : A.Fiber ι x) :
    A.proLift (γ.trans δ) a =
      ((A.proLift γ a).trans (A.proLift δ (A.proMonodromy γ a))).cast rfl
        (congrArg _ (A.proMonodromy_trans γ δ a)) := by
  refine A.proLift_unique _ a _ _ ?_
  rw [ProPath.map_trans, proj_proLift, proj_proLift, ← ProPath.cast_trans]

theorem proLift_refl (x : U (L.poles ι)) (a : A.Fiber ι x) :
    A.proLift (.refl x) a = (ProPath.refl a.val).cast rfl (by simp) := by
  refine A.proLift_unique _ a a _ ?_
  simp

theorem proLift_symm (γ : ProPath x y) (a : A.Fiber ι x) :
    A.proLift γ.symm (A.proMonodromy γ a) = (A.proLift γ a).symm.cast rfl (by simp) := by
  refine A.proLift_unique _ _ a _ ?_
  rw [ProPath.map_symm, proj_proLift, ProPath.symm_cast]

@[simp] theorem proMonodromy_of (γ : πpath x y) :
    A.proMonodromy (.of γ) = A.monodromy γ :=
  (A.pathAction ι).proAct_of γ

theorem proLift_of (γ : πpath x y) (a : A.Fiber ι x) :
    A.proLift (.of γ) a = (ProPath.of (A.lift γ a)).cast rfl (by simp) := by
  refine A.proLift_unique _ a _ _ ?_
  rw [ProPath.map_of, proj_lift, ProPath.of_cast]

theorem lc_proMonodromy (x y : U (L.poles ι)) (a : A.Fiber ι x) :
    IsLocallyConstant (fun γ : ProPath x y => A.proMonodromy γ a) :=
  (A.pathAction ι).lc a

theorem proLift_continuous {X : Type*} [TopologicalSpace X]
    {γ : X → ProPath x y} (hc : Continuous γ) (a : A.Fiber ι x)
    (b : A.Fiber ι y) (hb : ∀ t, b = A.proMonodromy (γ t) a) :
    Continuous (fun t => (A.proLift (γ t) a).cast rfl (congrArg _ (hb t))) := by
  refine ((ProPath.continuous_map _).isClosedEmbedding
    A.proj_proMap_injective).isEmbedding.continuous_iff.mpr ?_
  simp only [Function.comp_def, ProPath.map_cast, proj_proLift, ProPath.cast_cast]
  exact (ProPath.continuous_cast (A.proj_eq a) (A.proj_eq b)).comp hc

/-! ## Naturality -/

variable {A} {B : Cover L}

abbrev pullC (f : A →ₐ[L.R] B) (ι : k →+* ℂ) :
    C(B.Pt ι, A.Pt ι) := ⟨_,continuous_pull f ι⟩

theorem monodromy_pull (f : A →ₐ[L.R] B) (γ : πpath x y) (a : B.Fiber ι x) :
    A.monodromy γ (pullFiber f a) = pullFiber f (B.monodromy γ a) := by
  apply A.monodromy_eq γ _ _ ((B.lift γ a).map (pullC f ι))
  erw [← Path.Homotopic.Quotient.map_comp,
    πpath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f), proj_lift,
    Path.Homotopic.Quotient.cast_cast]
  rfl

theorem lift_pull (f : A →ₐ[L.R] B) (γ : πpath x y) (a : B.Fiber ι x) :
    A.lift γ (pullFiber f a) =
      ((B.lift γ a).map (pullC f ι)).cast rfl
        (congrArg Subtype.val (monodromy_pull f γ a)) := by
  refine A.lift_unique γ (pullFiber f a) (pullFiber f _) _ ?_
  erw [← Path.Homotopic.Quotient.map_comp,
    πpath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f), proj_lift,
    Path.Homotopic.Quotient.cast_cast]
  rfl

theorem proMonodromy_pull (f : A →ₐ[L.R] B) (γ : ProPath x y) (a : B.Fiber ι x) :
    A.proMonodromy γ (pullFiber f a) = pullFiber f (B.proMonodromy γ a) := by
  apply A.proMonodromy_eq γ _ _ ((B.proLift γ a).map (pullC f ι))
  erw [← ProPath.map_comp,
    ProPath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f),
    proj_proLift, ProPath.cast_cast]
  rfl

theorem proLift_pull (f : A →ₐ[L.R] B) (γ : ProPath x y) (a : B.Fiber ι x) :
    A.proLift γ (pullFiber f a) =
      ((B.proLift γ a).map (pullC f ι)).cast rfl
        (congrArg Subtype.val (proMonodromy_pull f γ a)) := by
  refine A.proLift_unique γ (pullFiber f a) (pullFiber f _) _ ?_
  erw [← ProPath.map_comp,
    ProPath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f),
    proj_proLift, ProPath.cast_cast]
  rfl

/-! ## Full faithfulness -/

variable (x)

/-- Determination by one fiber. -/
theorem faithfulFiber :
    Injective (fun f : A →ₐ[L.R] B =>
      (pullFiber f : B.Fiber ι x → A.Fiber ι x)) := by
  intro f g h
  apply pull_injective ι
  funext b
  exact congrArg Subtype.val
    ((A.monodromy (direct (B.proj ι b) x)).injective
      ((monodromy_pull f _ ⟨b,rfl⟩).trans ((congrFun h _).trans (monodromy_pull g _ _).symm)))

theorem RET.fullFiber [RET] [IsAlgClosed k] (g : B.Fiber ι x → A.Fiber ι x)
    (h : ∀ (γ : πpath x x) b, A.monodromy γ (g b) = g (B.monodromy γ b)) :
    ∃! f : A →ₐ[L.R] B, pullFiber f = g := by
  obtain ⟨t,ct,ht,et⟩ := Covering.exists_continuous_loops (B.isCoveringMap ι) (A.isCoveringMap ι)
    ((A.projFiber ι x).symm ∘ g ∘ B.projFiber ι x)
    (fun γ b => congrArg (A.projFiber ι x).symm (h γ _))
  obtain ⟨f,rfl,_⟩ := RET.full t ct (fun b => congrArg Subtype.val (ht b))
  have e : pullFiber f = g :=
    funext fun b => Subtype.ext (et ((B.projFiber ι x).symm b))
  exact ⟨f,e,fun _ he => faithfulFiber x (he.trans e.symm)⟩

theorem RET.equivFiber [RET] [IsAlgClosed k] (g : B.Fiber ι x ≃ A.Fiber ι x)
    (h : ∀ (γ : πpath x x) b, A.monodromy γ (g b) = g (B.monodromy γ b)) :
    ∃ f : A ≃ₐ[L.R] B, pullFiber f.toAlgHom = g := by
  obtain ⟨t,ht,et⟩ := Covering.exists_homeo_loops (B.isCoveringMap ι) (A.isCoveringMap ι)
    ((B.projFiber ι x).trans (g.trans (A.projFiber ι x).symm))
    (fun γ b => congrArg (A.projFiber ι x).symm (h γ _))
  obtain ⟨f,hf⟩ := RET.exists_equiv t (fun b => congrArg Subtype.val (ht b))
  exact ⟨f, funext fun b => Subtype.ext ((congrFun hf b.val).trans
    (et ((B.projFiber ι x).symm b)))⟩

variable {x} (A)

theorem exists_monodromy_eq (a : A.Fiber ι x) (b : A.Fiber ι y) :
    (∃ γ : πpath x y, A.monodromy γ a = b) ↔ Joined a.val b.val := by
  simp_rw [← (A.projFiber ι y).symm.injective.eq_iff]
  exact Covering.exists_monodromy_eq (A.isCoveringMap ι)
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)

theorem locallyPath (ι : k →+* ℂ) :
    LocallyPathConnectedSpace (A.Pt ι) :=
  Covering.locallyPath (A.isCoveringMap ι)

theorem connected_iff_monodromy (x : U (L.poles ι)) :
    ConnectedSpace (A.Pt ι) ↔ Nonempty (A.Fiber ι x) ∧
      ∀ a b : A.Fiber ι x, ∃ γ : πpath x x, A.monodromy γ a = b := by
  let m (a : A.Pt ι) := A.monodromy (direct (A.proj ι a) x) ⟨a,rfl⟩
  simp only [exists_monodromy_eq]
  constructor
  · intro h
    have := A.locallyPath ι
    have : PathConnectedSpace (A.Pt ι) := .of_locallyPathConnectedSpace
    exact ⟨h.toNonempty.map m, fun _ _ => PathConnectedSpace.joined _ _⟩
  · rintro ⟨ne,h⟩
    have j a : Joined a (m a).val :=
      (A.exists_monodromy_eq (x := A.proj ι a) ⟨a,rfl⟩ _).mp ⟨direct _ _,rfl⟩
    have : PathConnectedSpace (A.Pt ι) :=
      ⟨ne.map Subtype.val, fun a b => (j a).trans ((h _ _).trans (j b).symm)⟩
    infer_instance

/-! ## Local sections -/

def directSection (x : U (L.poles ι)) (a : A.Fiber ι x) (t : ℂ) : A.Pt ι :=
  (A.monodromy (direct x (toU _ t)) a).val

theorem tendsto_monodromy (a : A.Fiber ι x) :
    Tendsto (fun y => (A.monodromy (direct x y) a).val) (𝓝 x) (𝓝 a.val) :=
  (A.isCoveringMap ι).tendsto_monodromy_direct ((A.projFiber ι x).symm a)

theorem continuousAt_monodromy (a : A.Fiber ι x)
    (h : segment ℝ (x : ℂ) y ⊆ U (L.poles ι)) :
    ContinuousAt (fun y => (A.monodromy (direct x y) a).val) y := by
  apply (A.tendsto_monodromy (A.monodromy (direct x y) a)).congr'
  filter_upwards [eventually_direct_trans h] with _ he
  rw [← he, monodromy_trans]

@[simp] theorem directSection_coe (a : A.Fiber ι x) (y : U (L.poles ι)) :
    A.directSection x a y = (A.monodromy (direct x y) a).val := by
  rw [directSection, toU_coe]

theorem z_directSection (a : A.Fiber ι x) {t : ℂ} (ht : t ∈ U (L.poles ι)) :
    A.z (A.directSection x a t) = t :=
  (A.monodromy _ a).prop.trans (coe_toU ht)

theorem continuousAt_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    ContinuousAt (A.directSection x a) t := by
  let y : U (L.poles ι) := ⟨t,h (right_mem_segment ..)⟩
  change Tendsto _ (𝓝 t) (𝓝 (A.directSection x a y))
  rw [directSection_coe]
  exact (A.continuousAt_monodromy (y := y) a h).tendsto.comp (tendsto_toU y)

open Analytic

theorem holAt_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    HolAt (A.directSection x a) t :=
  (A.regAt_z_iff (A.continuousAt_directSection a h)).mp <|
    holAt_iff.mpr (analyticAt_id.congr
      (((isOpen_U _).eventually_mem (h (right_mem_segment ..))).mono
        (fun _ hw => (A.z_directSection a hw).symm)))

theorem analytic_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) (s : A) :
    AnalyticAt ℂ (fun w => A.directSection x a w s) t :=
  ((Sol.regAt_apply _ s).comp (A.holAt_directSection a h)).analyticAt

theorem monodromy_analytic (a : A.Fiber ι x) (s : A) :
    AnalyticAt ℂ (fun w => (A.monodromy (direct x (toU _ w)) a).val s) (x : ℂ) :=
  A.analytic_directSection a
    (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop) s

theorem proj_lift_direct (a : A.Fiber ι x) (y : U (L.poles ι)) :
    (A.lift (direct x y) a).map (A.projC ι) = direct _ _ := by
  rw [proj_lift, direct_cast]
  rfl

theorem extend_lift_direct {s : Set ℂ} (cs : Convex ℝ s) (hs : s ⊆ U (L.poles ι))
    (hx : (x : ℂ) ∈ s) (a : A.Fiber ι x)
    (r : Path (A.monodromy (direct x y) a).val (A.monodromy (direct x w) a).val)
    (hr : ∀ u, A.z (r u) ∈ s) :
    A.lift (direct x w) a = (A.lift (direct x y) a).trans (.mk r) := by
  apply A.proj_map_injective
  beta_reduce
  have e : (Path.Homotopic.Quotient.mk r).map (A.projC ι) = direct _ _ :=
    eq_direct (p := r.map (A.projC ι).continuous) cs hs hr
  rw [πpath.map_trans, e, proj_lift_direct, proj_lift_direct]
  apply (direct_trans cs hs _ _ _).symm
  · change A.z a.val ∈ s; rw [a.property]; exact hx
  · simpa using hr 0
  · simpa using hr 1

/-- In the format of `BranchAt` from `Curves.Integrals.PathDeriv`. -/
theorem branch_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    ∀ V ∈ 𝓝 (A.directSection x a t), ∀ᶠ w in 𝓝 t,
      ∃ r : Path (A.directSection x a t) (A.directSection x a w),
        (∀ u, r u ∈ V) ∧
          A.lift (direct x (toU _ w)) a =
            (A.lift (direct x (toU _ t)) a).trans (.mk r) := by
  intro V hV
  have := A.locallyPath ι
  obtain ⟨s,hs,os,cs,hx,ht⟩ :=
    exists_open_convex_of_segment_subset (isOpen_U _) h
  have hn : A.z ⁻¹' s ∈ 𝓝 (A.directSection x a t) := by
    apply (os.preimage (A.continuous_z ι)).mem_nhds
    show A.z _ ∈ s
    rw [z_directSection A a (hs ht)]
    exact ht
  filter_upwards [(A.continuousAt_directSection a h).tendsto.eventually
    (pathComponentIn_mem_nhds (inter_mem hV hn))] with _ hj
  obtain ⟨r,hr⟩ := hj
  exact ⟨r, fun u => (hr u).1, A.extend_lift_direct cs hs hx a r (fun u => (hr u).2)⟩

/-! ## The unit cover -/

namespace UnitCover

/-- The unique sheet of the unit cover. -/
def sheet (x : U (L.poles ι)) : (unit L).Fiber ι x :=
  ⟨(L.solEquiv ι).symm x, congrArg Subtype.val ((L.solEquiv ι).apply_symm_apply x)⟩

theorem eq_sheet (a : (unit L).Fiber ι x) : a = sheet x :=
  Subtype.ext ((L.solEquiv ι).injective
    (Subtype.ext (a.property.trans (sheet x).property.symm)))

theorem monodromy_unit (γ : πpath x y) (a : (unit L).Fiber ι x) :
    (unit L).monodromy γ a = sheet y :=
  eq_sheet _

theorem lift_unit (γ : πpath x y) :
    (unit L).lift γ (sheet x) =
      (γ.map ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))).cast rfl
        (congrArg Subtype.val (monodromy_unit γ _)) := by
  refine (unit L).lift_unique γ _ (sheet y) _ ?_
  erw [← Path.Homotopic.Quotient.map_comp, πpath.map_congr _
    (f := ((unit L).projC ι).comp ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))) (g := .id _)
    ((L.solEquiv ι).apply_symm_apply), πpath.map_id]
  rfl

theorem proMonodromy_unit (γ : ProPath x y) (a : (unit L).Fiber ι x) :
    (unit L).proMonodromy γ a = sheet y :=
  eq_sheet _

theorem proLift_unit (γ : ProPath x y) :
    (unit L).proLift γ (sheet x) =
      (γ.map ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))).cast rfl
        (congrArg Subtype.val (proMonodromy_unit γ _)) := by
  refine (unit L).proLift_unique γ _ (sheet y) _ ?_
  erw [← ProPath.map_comp, ProPath.map_congr _
    (f := ((unit L).projC ι).comp ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))) (g := .id _)
    ((L.solEquiv ι).apply_symm_apply), ProPath.map_id]
  rfl

end UnitCover

end OAI.NumberTheory.Transcendence.Curves.Cover
