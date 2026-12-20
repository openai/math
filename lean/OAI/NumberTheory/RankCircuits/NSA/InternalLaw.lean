/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Law

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Legality on internal types
-/

theorem IsInternal.comp {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}}
    {f : B → C} (hf : IsInternal f) {g : A → B} (hg : IsInternal g) :
    IsInternal (fun x => f (g x)) := by
  rcases hf with ⟨f,rfl⟩
  rcases hg with ⟨g,rfl⟩
  exact ⟨icomp f g,funext fun _ => (icomp_apply ..).symm⟩

theorem isInternal_const (A : Obj.{u}) {B : Obj.{v}} (y : B) :
    IsInternal (fun _ : A => y) :=
  ⟨iconst A y, funext fun _ => (iconst_apply ..).symm⟩

/-- Space of an internal type. -/
def internalSpace (A : Obj.{u}) : Space where
  Carrier := A
  plot := IsInternal
  empty {I} h _ := by
    obtain ⟨f⟩ : Nonempty (I ⟶ᵢ A) := by
      standardize with h
      exact ⟨fun i => (h ⟨i⟩).elim⟩
    exact ⟨f,funext fun i => (h ⟨i⟩).elim⟩
  reindex h r := h.comp (isInternal_arr r)


  patch := by
    rintro I p x y z ⟨f,rfl⟩ ⟨g,rfl⟩ hl hr
    obtain ⟨h,hf,hg⟩ : ∃ h : I ⟶ᵢ A,
        (∀ i, i ∈ p → h i = f i) ∧ (∀ i, i ∉ p → h i = g i) := by
      standardize
      classical
      exact ⟨fun i => if p i then f i else g i,fun _ h => ite_eq_left h,fun _ h => ite_eq_right h⟩
    refine ⟨h,funext fun i => ?_⟩
    by_cases hi : i ∈ p
    · exact (hl i hi).trans (hf i hi).symm
    · exact (hr i hi).trans (hg i hi).symm

/-- Internal dynamic type for values of varying type. -/
abbrev Dyn := fixed GermKit.D

@[internal] def ibox {A : Obj.{u}} (x : A) : Dyn.{u} :=
  ★(GermKit.D.mk A x)

theorem ibox_inj {A : Obj.{u}} {x y : A} : ibox x = ibox y → x = y := by
  standardize
  exact fun h => GermKit.dyn_inj h

instance (A : Obj.{u}) : Law A (internalSpace Dyn.{u}) := ⟨ibox⟩

instance (A : Obj) : AllLegal A :=
  ⟨fun x I => isInternal_const I (ibox x)⟩


theorem plot_internal {I : Probe} {A : Obj.{u}} (x : I → A) :
    Plot x ↔ IsInternal x := by
  change IsInternal (fun i => ibox (x i)) ↔ _
  constructor
  · rintro ⟨g,hg⟩
    have h : ∀ i, ∃ a : A, ibox a = g i := fun i => ⟨x i,congrFun hg i⟩
    obtain ⟨f,hf⟩ : ∃ f : I ⟶ᵢ A, ∀ i, ibox (f i) = g i := by
      standardize with h
      choose f hf using h
      exact ⟨f,hf⟩
    exact ⟨f,funext fun i => ibox_inj ((congrFun hg i).trans (hf i).symm)⟩
  · intro h
    apply IsInternal.comp _ h
    refine ⟨★(GermKit.D.mk A),funext ?_⟩
    standardize
    intro
    rfl

theorem Plot.internal {I : Probe} {A : Obj.{u}} {x : I → A}
    (h : Plot x) : IsInternal x :=
  (plot_internal x).mp h

theorem plot_arr {I : Probe} {A : Obj.{u}} (x : I ⟶ᵢ A) :
    Plot (fun i => x i) :=
  (plot_internal _).mpr (isInternal_arr x)

theorem plot_id (I : Probe) : Plot (fun i : I => i) :=
  (plot_internal _).mpr ⟨iid I, funext fun _ => (iid_apply ..).symm⟩


theorem IsInternal.legal {A : Obj.{u}} {B : Obj.{v}} {f : A → B}
    (hf : IsInternal f) : Legal f :=
  legal_fun fun _ _ hx => (plot_internal _).mpr (hf.comp hx.internal)

theorem plot_iff_legal {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} : Plot x ↔ Legal x := by
  constructor
  · intro h
    apply legal_fun
    intro J r hr
    obtain ⟨r,rfl⟩ := hr.internal
    exact h.reindex r
  · exact fun h => h.map (plot_id I)

theorem Plot.asLegal {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} (h : Plot x) : Legal x :=
  plot_iff_legal.mp h

theorem Testable.exists_retract {A : Obj} [h : Testable A] :
    ∃ (I : Probe) (r : I ⟶ᵢ A) (s : A ⟶ᵢ I), ∀ a, r (s a) = a := by
  obtain ⟨ha,h⟩ := h
  obtain ⟨I,fin,eq,b⟩ : ∃ I : Obj.{3}, HFinite I ∧ hcard I = hcard A ∧
      ∃ (r : I ⟶ᵢ A) (s : A ⟶ᵢ I), ∀ a, r (s a) = a := by
    standardize with ha
    let := Fintype.ofFinite A
    let e : A ≃ ULift.{3} (Fin (Fintype.card A)) := (Fintype.equivFin A).trans Equiv.ulift.symm
    exact ⟨_,inferInstance,Nat.card_congr e.symm,e.symm,e,e.left_inv⟩
  exact ⟨⟨I,fin,eq ▸ h⟩,b⟩

theorem Legal.internal {A : Obj.{u}} {B : Obj.{v}} [Testable A] {f : A → B}
    (h : Legal f) : IsInternal f := by
  obtain ⟨I,r,s,e⟩ := Testable.exists_retract (A := A)
  have := (h.map (plot_arr r)).internal.comp (isInternal_arr s)
  simpa [e] using this


instance : Law Prop (internalSpace (fixed Prop)) := ⟨std⟩

instance : AllLegal Prop := ⟨fun p I => isInternal_const I (std p)⟩

def IsPredicate {A : Obj} (p : A → Prop) : Prop :=
  ∃ q : IPred A, ∀ a, p a ↔ a ∈ q

theorem predicate_iff {A : Obj} (p : A → Prop) :
    IsPredicate p ↔ IsInternal (fun a => std (p a)) := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,funext fun a => truth_ext ((truth_std _).trans (h a))⟩
  · rintro ⟨q,h⟩
    exact ⟨q,fun a => (truth_std _).symm.trans
      (iff_of_eq (congrArg Truth (congrFun h a)))⟩

theorem plot_prop {I : Probe} (p : I → Prop) :
    Plot p ↔ IsPredicate p :=
  (predicate_iff p).symm

theorem legal_std_prop : Legal (fun p : Prop => std p) :=
  legal_fun fun _ _ h => (plot_internal _).mpr h

theorem legal_truth : Legal Truth :=
  legal_fun fun _ x h =>
    show IsInternal (fun i => std (Truth (x i))) from by simpa using h.internal


theorem Legal.predicate {A : Obj} [Testable A] {p : A → Prop} (h : Legal p) :
    IsPredicate p :=
  (predicate_iff p).mpr <| Legal.internal <|
    legal_fun fun _ _ hx => legal_std_prop.map (h.map hx)

theorem IsPredicate.legal {A : Obj} {p : A → Prop} (h : IsPredicate p) : Legal p :=
  legal_fun fun _ _ hx => ((predicate_iff p).mp h).comp hx.internal


theorem plot_ibox {I : Probe} {A : I → Obj} {x : ∀ i, A i} (h : Plot x) :
    Plot (fun i => ibox (x i)) :=
  (plot_internal _).mpr h

theorem Legal.dinternal {A : Obj.{u}} [Testable A] {B : A ⟶ᵢ fixed (Type v)}
    {x : ∀ a, B a} (h : Legal x) :
    ∃ g : DArr B, x = g := by
  have hx : Legal (fun a => ibox (x a)) :=
    legal_fun fun _ _ hr => plot_ibox (h.map hr)
  obtain ⟨f,hf⟩ := hx.internal
  have t : ∀ a, ∃ y : B a, ibox y = f a := fun a => ⟨x a,congrFun hf a⟩
  obtain ⟨g,hg⟩ : ∃ g : DArr B, ∀ a, ibox (g a) = f a := by
    standardize with t
    choose g hg using t
    exact ⟨g,hg⟩
  exact ⟨g,funext fun a => ibox_inj ((congrFun hf a).trans (hg a).symm)⟩

-- For automation
theorem legal_auto {α : Sort u} {S : Space} [Law α S] [AllLegal α]
    (x : α) : Legal x := legal_all x

end OAI.NumberTheory.RankCircuits.NSA
