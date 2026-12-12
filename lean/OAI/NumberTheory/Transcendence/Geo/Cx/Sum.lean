module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Direct sum of complexes

Use `sum.ι X a`, `sum.π X a` for both chains and cohomology.
`sum.ext` detects equality via all projections, and `sum.induction`
reduces a computation to inclusions from summands. Likewise `sum.H_ext`,
`sum.H_induction`. `sum.HEquiv` identifies the cohomology with
the direct sum (DFinsupp) of cohomologies.

`sum.desc`, `sum.map` for cochain maps. `sum.homotopy` for homotopies.
`sumF` is the pointwise construction.
-/

@[expose] public section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {I : Type*} {X : I → Cx} {Y : I → Cx} {Z : I → Cx} {T : Cx} {a b : I} {i j : ℤ}
  {R : Type*} [Ring R]

@[implicit_reducible]
def sum (X : I → Cx) : Cx where
  E i := .of (Π₀ a, (X a).E i)
  d h := DFinsupp.mapRange.addMonoidHom (fun a => (X a).d h)
  d_d _ _ _ := DFinsupp.ext fun _ => d_d ..

namespace sum

open scoped Classical

def π (X : I → Cx) (a : I) : sum X ⟶ₖ X a where
  f _ := DFinsupp.evalAddMonoidHom a
  comm _ _ := rfl

@[ext] lemma ext {x y : (sum X).E i}
    (h : ∀ a, (π X a).f i x = (π X a).f i y) : x = y :=
  DFinsupp.ext h

-- Prefer `π` after operations when needed. For d this is the reverse of
-- the default simp direction.
lemma π_d (h : i+1=j) (x : (sum X).E i) :
    (π X a).f j ((sum X).d h x) = (X a).d h ((π X a).f i x) := rfl

def ι (X : I → Cx) (a : I) : X a ⟶ₖ sum X where
  f i := DFinsupp.singleAddHom (fun b => (X b).E i) a
  comm {i j} h x := by
    change (DFinsupp.mapRange.addMonoidHom (fun b => (X b).d h) (DFinsupp.single a x)) =
      DFinsupp.single a ((X a).d h x)
    simp

@[simp] lemma π_ι_f (x : (X a).E i) : (π X a).f i ((ι X a).f i x) = x :=
  DFinsupp.single_eq_same (β := fun a => (X a).E i) (i := a) (b := x)

@[simp] lemma π_ι_f_ne (h : a ≠ b) (x : (X b).E i) : (π X a).f i ((ι X b).f i x) = 0 :=
  DFinsupp.single_eq_of_ne (β := fun a => (X a).E i) (b := x) h

@[simp] lemma π_ι : (π X a).comp (ι X a) = Hom.id _ := by ext; simp
@[simp] lemma π_ι_ne (h : a ≠ b) : (π X a).comp (ι X b) = 0 := by ext; simp [h]

@[simp] lemma π_ι_H (x : (X a).H i) : (π X a).H i ((ι X a).H i x) = x := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_ι, Hom.id_H]; rfl

@[simp] lemma π_ι_H_ne (h : a ≠ b) (x : (X b).H i) : (π X a).H i ((ι X b).H i x) = 0 := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_ι_ne h, Hom.zero_H]; rfl

@[elab_as_elim]
lemma induction {p : (sum X).E i → Prop} (x : (sum X).E i)
    (zero : p 0) (incl : ∀ a y, p ((ι X a).f i y))
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  DFinsupp.induction (p := p) x zero (fun a y _ _ _ => add _ _ (incl a y))

instance [∀ a, Subsingleton ((X a).E i)] : Subsingleton ((sum X).E i) :=
  ⟨fun _ _ => ext fun _ => Subsingleton.elim ..⟩

lemma finite (x : (sum X).E i) : ∃ s : Finset I, ∀ a, a ∉ s → (π X a).f i x = 0 :=
  ⟨DFinsupp.support x, fun _ h => DFinsupp.notMem_support_iff.mp h⟩

lemma sum_ι_π (s : Finset I) (x : (sum X).E i) (hx : ∀ a, a ∉ s → (π X a).f i x = 0) :
    ∑ a ∈ s, (ι X a).f i ((π X a).f i x) = x := by
  apply ext; intro a
  rw [map_sum, Finset.sum_eq_single a]
  · simp
  · exact fun _ _ h => π_ι_f_ne h.symm _
  · intro h; simp [hx _ h]

lemma isGE {m : ℤ} (h : ∀ a, (X a).IsGE m) : (sum X).IsGE m := by
  intro i hi
  have := fun a => h a i hi
  infer_instance

lemma isLE {m : ℤ} (h : ∀ a, (X a).IsLE m) : (sum X).IsLE m := by
  intro i hi
  have := fun a => h a i hi
  infer_instance

section
variable [∀ a, (X a).Scalar R]

instance : (sum X).Scalar R where
  inst i := inferInstanceAs (Module R (Π₀ a, (X a).E i))
  d_smul _ _ _ := ext fun _ => d_smul ..

@[simp] lemma linear_π : (π X a).Linear R := fun _ _ _ => rfl

@[simp] lemma π_smul (r : R) (x : (sum X).E i) :
    (π X a).f i (r • x) = r • (π X a).f i x := rfl

@[simp] lemma linear_ι : (ι X a).Linear R := by
  intro i r x
  apply ext; intro b
  obtain rfl | h := eq_or_ne b a
  · simp
  · simp [h]

end

/-! ## Cohomology -/

lemma cycle_iff (x : (sum X).E i) :
    (sum X).Cycle x ↔ ∀ a, (X a).Cycle ((π X a).f i x) := by
  refine ⟨fun h _ => h.map _, fun h => ext fun a => ?_⟩
  rw [π_d, (h a).d_zero, map_zero]

lemma bdry_iff (x : (sum X).E i) :
    (sum X).Bdry x ↔ ∀ a, (X a).Bdry ((π X a).f i x) := by
  refine ⟨fun h _ => h.map _, fun h => ?_⟩
  obtain ⟨s,hs⟩ := finite x
  rw [← sum_ι_π s x hs, ← mem_boundaries]
  exact AddSubgroup.sum_mem _ fun a _ => (h a).map _

lemma H_ext {x y : (sum X).H i} (h : ∀ a, (π X a).H i x = (π X a).H i y) : x = y := by
  obtain ⟨z, hz, he⟩ := cl_surj (x-y)
  rw [← sub_eq_zero, ← he, cl_eq_zero hz, bdry_iff]
  intro a
  rw [← cl_eq_zero (hz.map _), ← Hom.H_cl _ hz, he, map_sub, h, sub_self]

lemma H_finite (x : (sum X).H i) : ∃ s : Finset I, ∀ a, a ∉ s → (π X a).H i x = 0 := by
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨s,hs⟩ := finite x
  exact ⟨s, by simp +contextual [hx,hs]⟩

lemma H_sum_ι_π (s : Finset I) (x : (sum X).H i) (hx : ∀ a, a ∉ s → (π X a).H i x = 0) :
    ∑ a ∈ s, (ι X a).H i ((π X a).H i x) = x := by
  apply H_ext; intro a
  rw [map_sum, Finset.sum_eq_single a]
  · simp
  · exact fun _ _ h => π_ι_H_ne h.symm _
  · intro h; simp [hx _ h]

@[elab_as_elim]
lemma H_induction {p : (sum X).H i → Prop} (x : (sum X).H i)
    (zero : p 0) (incl : ∀ a y, p ((ι X a).H i y))
    (add : ∀ x y, p x → p y → p (x + y)) : p x := by
  obtain ⟨s,hs⟩ := H_finite x
  rw [← H_sum_ι_π s x hs]
  exact Finset.sum_induction _ _ add zero (fun _ _ => incl ..)

instance [∀ a, Subsingleton ((X a).H i)] : Subsingleton ((sum X).H i) :=
  ⟨fun _ _ => H_ext fun _ => Subsingleton.elim ..⟩

lemma acyclic (h : ∀ a, (X a).Acyclic) : (sum X).Acyclic := by
  intro i
  have := fun a => h a i
  infer_instance

def HForward (X : I → Cx) (i : ℤ) : (sum X).H i →+ Π₀ a, (X a).H i where
  toFun x := {
    toFun a := (π X a).H i x
    support' := Trunc.mk ⟨(H_finite x).choose.val, fun a =>
      (em (a ∈ (H_finite x).choose)).imp id ((H_finite x).choose_spec a)⟩ }
  map_zero' := DFinsupp.ext fun a => map_zero ((π X a).H i)
  map_add' x y := DFinsupp.ext fun a => map_add ((π X a).H i) x y

/-- Cohomology commutes with direct sums. -/
def HEquiv (X : I → Cx) (i : ℤ) : (sum X).H i ≃+ Π₀ a, (X a).H i :=
  AddEquiv.ofBijective (HForward X i) (by
    refine ⟨fun _ _ h => H_ext (DFunLike.congr_fun h), ?_⟩
    intro y
    refine ⟨∑ a ∈ y.support, (ι X a).H i (y a), DFinsupp.ext fun a => ?_⟩
    change (π X a).H i _ = _
    rw [map_sum, Finset.sum_eq_single a]
    · simp
    · exact fun _ _ h => π_ι_H_ne h.symm _
    · intro h; simp [DFinsupp.notMem_support_iff.mp h])

@[simp] lemma HEquiv_apply (x : (sum X).H i) (a) : HEquiv X i x a = (π X a).H i x := rfl

@[simp] lemma π_HEquiv_symm (y : Π₀ a, (X a).H i) :
    (π X a).H i ((HEquiv X i).symm y) = y a :=
  DFunLike.congr_fun ((HEquiv X i).apply_symm_apply y) a

lemma HEquiv_ι [DecidableEq I] (x : (X a).H i) :
    HEquiv X i ((ι X a).H i x) = DFinsupp.single a x := by
  apply DFinsupp.ext
  intro b
  obtain rfl | h := eq_or_ne b a
  · simp
  · simp [h, h.symm]

@[simp] lemma HEquiv_smul [∀ a, (X a).Scalar R] (r : R) (x : (sum X).H i) :
    HEquiv X i (r • x) = r • HEquiv X i x :=
  DFinsupp.ext fun _ => linear_π.H_smul r x

section
variable {A : Type*} [AddCommGroup A]

def HDesc (f : ∀ a, (X a).H i →+ A) : (sum X).H i →+ A :=
  (DFinsupp.sumAddHom f).comp (HEquiv X i).toAddMonoidHom

@[simp] lemma HDesc_ι (f : ∀ a, (X a).H i →+ A) (x : (X a).H i) :
    HDesc f ((ι X a).H i x) = f a x := by
  simp [HDesc, HEquiv_ι]

/-- Extend additively on terms. -/
def extend (f : ∀ a, (X a).E i →+ A) : (sum X).E i →+ A :=
  DFinsupp.sumAddHom f

@[simp] lemma extend_ι (f : ∀ a, (X a).E i →+ A) (x : (X a).E i) :
    extend f ((ι X a).f i x) = f a x :=
  DFinsupp.sumAddHom_single f a x

end

/-! ## Maps -/

lemma hom_ext {f g : sum X ⟶ₖ T} (h : ∀ a, f.comp (ι X a) = g.comp (ι X a)) :
    f = g := by
  apply Hom.ext
  intro i x
  induction x using induction with
  | zero => simp
  | incl a y => exact congrArg (fun p => p.f i y) (h a)
  | add _ _ h₁ h₂ => simp [h₁,h₂]

def desc (f : ∀ a, X a ⟶ₖ T) : sum X ⟶ₖ T where
  f i := extend fun a => (f a).f i
  comm h x := by
    induction x using induction with
    | zero => simp
    | incl => simp
    | add _ _ h₁ h₂ => simp [h₁,h₂]

@[simp] lemma desc_ι_f (f : ∀ a, X a ⟶ₖ T) (x : (X a).E i) :
    (desc f).f i ((ι X a).f i x) = (f a).f i x := extend_ι (fun b => (f b).f i) _

@[simp] lemma desc_ι (f : ∀ a, X a ⟶ₖ T) (a : I) :
    (desc f).comp (ι X a) = f a := by ext; simp

@[simp] lemma desc_ι_H (f : ∀ a, X a ⟶ₖ T) (x : (X a).H i) :
    (desc f).H i ((ι X a).H i x) = (f a).H i x := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, desc_ι]

lemma semilinear_iff {S : Type*} [Ring S] [∀ a, (X a).Scalar R] [T.Scalar S]
    {σ : R →+* S} {f : sum X ⟶ₖ T} :
    f.Semilinear σ ↔ ∀ a, (f.comp (ι X a)).Semilinear σ := by
  refine ⟨fun h _ => h.comp linear_ι.semi, ?_⟩
  intro h i r x
  induction x using induction with
  | zero => simp
  | incl a y =>
      rw [← linear_ι.map_smul]
      exact h a i r y
  | add _ _ h₁ h₂ => simp [smul_add,h₁,h₂]

lemma linear_iff [∀ a, (X a).Scalar R] [T.Scalar R] {f : sum X ⟶ₖ T} :
    f.Linear R ↔ ∀ a, (f.comp (ι X a)).Linear R := semilinear_iff (σ := RingHom.id R)

def map (f : ∀ a, X a ⟶ₖ Y a) : sum X ⟶ₖ sum Y where
  f i := DFinsupp.mapRange.addMonoidHom fun a => (f a).f i
  comm h x := ext fun a => (f a).comm h ((π X a).f _ x)

section
variable (f : ∀ a, X a ⟶ₖ Y a)

@[simp] lemma π_map_f (x : (sum X).E i) :
    (π Y a).f i ((map f).f i x) = (f a).f i ((π X a).f i x) := rfl

@[simp] lemma π_map : (π Y a).comp (map f) = (f a).comp (π X a) := rfl

@[simp] lemma map_ι_f (x : (X a).E i) :
    (map f).f i ((ι X a).f i x) = (ι Y a).f i ((f a).f i x) := by
  apply ext; intro b
  obtain rfl | h := eq_or_ne b a
  · simp
  · simp [h]

@[simp] lemma map_ι : (map f).comp (ι X a) = (ι Y a).comp (f a) := by ext; simp

@[simp] lemma π_map_H (x : (sum X).H i) :
    (π Y a).H i ((map f).H i x) = (f a).H i ((π X a).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_map, Hom.comp_H]
  rfl

@[simp] lemma map_ι_H (x : (X a).H i) :
    (map f).H i ((ι X a).H i x) = (ι Y a).H i ((f a).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, map_ι, Hom.comp_H]
  rfl

lemma map_linear [∀ a, (X a).Scalar R] [∀ a, (Y a).Scalar R]
    (h : ∀ a, (f a).Linear R) : (map f).Linear R :=
  fun _ r _ => ext fun a => (h a).map_smul r _

lemma qiso_map (h : ∀ a, (f a).Qiso) : (map f).Qiso := by
  intro i
  constructor
  · intro x y e
    apply H_ext; intro a
    apply (h a i).1
    simp only [← π_map_H, e]
  · intro y
    induction y using H_induction with
    | zero => exact ⟨0, map_zero _⟩
    | incl a y =>
        obtain ⟨x,rfl⟩ := (h a i).2 y
        exact ⟨_, map_ι_H f x⟩
    | add _ _ h₁ h₂ =>
        obtain ⟨x,rfl⟩ := h₁; obtain ⟨y,rfl⟩ := h₂
        exact ⟨_, map_add _ x y⟩

end

@[simp] lemma map_id : map (fun a => Hom.id (X a)) = Hom.id _ := by ext; simp

lemma map_comp (g : ∀ a, Y a ⟶ₖ Z a) (f : ∀ a, X a ⟶ₖ Y a) :
    map (fun a => (g a).comp (f a)) = (map g).comp (map f) := by ext; simp

/-- To give a homotopy it suffices to give one on each summand. -/
def homotopy {f g : sum X ⟶ₖ T}
    (H : ∀ a, Homotopy (f.comp (ι X a)) (g.comp (ι X a))) :
    Homotopy f g where
  s i := extend fun a => (H a).s i
  s_d h x := by
    induction x using induction with
    | zero => simp
    | incl => simp [Homotopy.s_d]
    | add _ _ h₁ h₂ =>
        simp only [map_add, h₁,h₂, map_sub]
        rw [sub_add_sub_comm, sub_add_sub_comm]

@[simp] lemma homotopy_s_ι {f g : sum X ⟶ₖ T}
    (H : ∀ a, Homotopy (f.comp (ι X a)) (g.comp (ι X a))) (x : (X a).E i) :
    (homotopy H).s i ((ι X a).f i x) = (H a).s i x :=
  extend_ι (fun a => (H a).s i) _

end sum

/-! ## Diagrams -/

variable {C : Type*} [Category* C] {c d : C}

@[implicit_reducible]
def sumF (P : I → C ⥤ Cx) : C ⥤ Cx where
  obj c := sum fun a => (P a).obj c
  map u := sum.map fun a => (P a).map u
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

@[simp] lemma sumF_obj (P : I → C ⥤ Cx) :
    (sumF P).obj c = sum fun a => (P a).obj c := rfl

@[simp] lemma sumF_map (P : I → C ⥤ Cx) (u : c ⟶ d) :
    (sumF P).map u = sum.map fun a => (P a).map u := rfl

instance (P : I → C ⥤ Cx) [∀ a, ScalarF R (P a)] : ScalarF R (sumF P) where
  scalar c := inferInstanceAs ((sum fun a => (P a).obj c).Scalar R)
  linear u := sum.map_linear _ (fun _ => linear_map _ u)

namespace sumF

variable {J : Type u} {P Q : J → C ⥤ Cx.{max u v}} {A : C ⥤ Cx.{max u v}}

def ι (P : J → C ⥤ Cx.{max u v}) (j : J) : P j ⟶ sumF P where
  app c := sum.ι (fun a => (P a).obj c) j
  naturality _ _ u := (sum.map_ι (fun a => (P a).map u)).symm

def π (P : J → C ⥤ Cx.{max u v}) (j : J) : sumF P ⟶ P j where
  app _ := sum.π _ j
  naturality _ _ _ := rfl

@[simp] lemma ι_app (j : J) : (ι P j).app c = sum.ι (fun a => (P a).obj c) j := rfl

@[simp] lemma π_app (j : J) : (π P j).app c = sum.π _ j := rfl

lemma hom_ext {f g : sumF P ⟶ A} (h : ∀ j, ι P j ≫ f = ι P j ≫ g) : f = g :=
  NatTrans.ext (funext fun c => sum.hom_ext fun j => congrArg (·.app c) (h j))

def desc (f : ∀ j, P j ⟶ A) : sumF P ⟶ A where
  app c := sum.desc fun j => (f j).app c
  naturality _ _ u := by
    apply sum.hom_ext
    intro j
    simp only [comp_eq, sumF_map, Hom.comp_assoc, sum.map_ι, sum.desc_ι]
    rw [← Hom.comp_assoc, sum.desc_ι]
    exact (f j).naturality u

@[simp] lemma desc_app (f : ∀ j, P j ⟶ A) :
    (desc f).app c = sum.desc fun j => (f j).app c := rfl

@[reassoc (attr := simp)] lemma ι_desc (f : ∀ j, P j ⟶ A) (j : J) :
    ι P j ≫ desc f = f j :=
  NatTrans.ext (funext fun _ => sum.desc_ι _ _)

def map (f : ∀ j, P j ⟶ Q j) : sumF P ⟶ sumF Q where
  app c := sum.map fun j => (f j).app c
  naturality _ _ u := by
    simp only [comp_eq, sumF_map, ← sum.map_comp]
    congr 1
    funext j
    exact (f j).naturality u

@[simp] lemma map_app (f : ∀ j, P j ⟶ Q j) :
    (map f).app c = sum.map fun j => (f j).app c := rfl

@[reassoc (attr := simp)] lemma ι_map (f : ∀ j, P j ⟶ Q j) (j : J) :
    ι P j ≫ map f = f j ≫ ι Q j :=
  NatTrans.ext (funext fun _ => sum.map_ι _)

end sumF

open CategoryTheory.Limits

/-- Direct sum as a categorical coproduct. -/
def sum.isColimit {J : Type u} (X : J → Cx.{max u v}) :
    IsColimit (Cofan.mk (f := X) (sum X) (ι X)) :=
  Cofan.IsColimit.mk _ (fun t => desc t.inj)
    (fun t j => desc_ι t.inj j)
    (fun t _ h => hom_ext fun j => (h j).trans (desc_ι t.inj j).symm)

/-- Direct sum as a categorical coproduct. -/
def sumF.isColimit {J : Type u} (P : J → C ⥤ Cx.{max u v}) : IsColimit (Cofan.mk _ (ι P)) :=
  Cofan.IsColimit.mk _ (fun t => desc t.inj)
    (fun t j => ι_desc t.inj j)
    (fun t _ h => hom_ext fun j => (h j).trans (ι_desc t.inj j).symm)

end OAI.NumberTheory.Transcendence.Cx
