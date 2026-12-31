module

public import OAI.NumberTheory.Langlands.Hyper.Stage
public import OAI.NumberTheory.Langlands.Hyper.SemiPost

/-!
# Universal property of the sealed stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k K K' : Type} [Field k] [Field K] [Field K']
  {σ : k →+* K} {τ : K →+* K'} {υ : k →+* K'}

lemma Grade.SDegree.degree
    {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {a : Grade k A} {b : Grade k B} {m} {f : A →ₗ[k] B} (h : a.SDegree b m f) :
    a.Degree b m f := Grade.degree_of_homog h

namespace DGA
variable {A B D : Type*} [Ring A] [Ring B] [Ring D] [Algebra k A] [Algebra K B]
  [Algebra K' D] {a : DGA k A} {b : DGA K B} {d : DGA K' D}

structure IsMap (a : DGA k A) (b : DGA K B) (f : A →ₛₗ[σ] B) : Prop where
  degree : a.SDegree b.toGrade 0 f
  one : f 1 = 1
  mul (x y) : f (x*y) = f x * f y
  comm (x) : b.d (f x) = f (a.d x)

lemma IsMap.comp {f : A →ₛₗ[σ] B} {g : B →ₛₗ[τ] D} [RingHomCompTriple σ τ υ]
    (hg : b.IsMap d g) (hf : a.IsMap b f) : a.IsMap d (g.comp f) where
  degree := .of_pres fun _ _ hx => hg.degree.pres (hf.degree.pres hx)
  one := by rw [LinearMap.comp_apply, hf.one, hg.one]
  mul x y := by rw [LinearMap.comp_apply, hf.mul, hg.mul]; rfl
  comm x := by rw [LinearMap.comp_apply, hg.comm, hf.comm]; rfl

def IsMap.lower [CharZero k] {f : A →ₛₗ[σ] B} (hf : a.IsMap b f) :
    a.Hom (b.narrow σ) where
  toAlgHom := AlgHom.ofLinearMap (Down.lower f) hf.one hf.mul
  degree := hf.degree.lower
  commute' := hf.comm

variable {A' : Type*} [Ring A'] [Algebra k A'] {a' : DGA k A'}

def IsMap.hom {f : A →ₗ[k] A'} (hf : a.IsMap a' f) : a.Hom a' where
  toAlgHom := AlgHom.ofLinearMap f hf.one hf.mul
  degree := hf.degree.degree
  commute' := hf.comm

lemma Hom.isMap (f : a.Hom a') : a.IsMap a' f.toAlgHom.toLinearMap where
  degree := .of_pres fun _ _ => f.degree.pres
  one := map_one f
  mul := map_mul f
  comm := f.commute

lemma IsMap.id (a : DGA k A) : a.IsMap a LinearMap.id where
  degree := .of_pres fun _ _ hx => hx
  one := rfl
  mul _ _ := rfl
  comm _ := rfl

end DGA

namespace Family.Slot

open CategoryTheory
variable [CharZero k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module k L] (T : Trial k C L)
  {Q F : Type} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  {P : Family k Q F L}
  {A : Type} [Ring A] [Algebra k A] {a : Signed k A}
  (s : P.Slot 1) (r : Attach a.dga P.gr)

local notation "S" => s.stage T r

lemma res_gen {X Y} (u : X ⟶ Y) (x) :
    (S).V.res u ((S).gen Y x) = (S).gen X (P.res T u x) := by
  rw [stage_eq]
  exact (P.ext T r).tower.res_gen _ _

lemma d_gen (X x) :
    ((S).V.str X).d ((S).gen X x) = (S).sections.app X (r.d (P.label T x)) := by
  rw [stage_eq]
  exact ((P.ext T r).tower.rel X).d_gen _

lemma degree_gen (X) :
    (P.packetGr T X).Degree ((S).V.str X).toGrade 0 ((S).gen X) := by
  rw [stage_eq]
  exact Free.degree_gen _ _

lemma internal_base (X) {i x} (hx : a.Homog i x) :
    ((S).internal.gr X).Homog i ((S).sections.app X x) := by
  rw [stage_eq]
  exact ((P.ext T r).tower.rel X).internal_base hx

lemma internal_gen (X) {i x} (hx : (P.packetGr T X).Homog i x) :
    ((S).internal.gr X).Homog (i+1) ((S).gen X x) := by
  rw [stage_eq]
  exact ((P.ext T r).tower.rel X).internal_gen hx

lemma stage_entry (X x) :
    (S).entry.app X x = (S).gen X (s.part T X x) := by rw [stage_eq]; rfl

@[elab_as_elim]
lemma stage_induction (X) {p : (S).V.obj X → Prop}
    (base : ∀ x, p ((S).sections.app X x))
    (gen : ∀ x, p ((S).gen X x))
    (add : ∀ x y, p x → p y → p (x+y))
    (mul : ∀ x y, p x → p y → p (x*y))
    (x) : p x := by
  revert p x
  rw [stage_eq]
  intro p b g a m x
  exact Free.induction _ _ x b g m a

lemma stage_free {B : Type*} [Ring B] [Algebra K B] {b : DGA K B}
    {f : A →ₛₗ[σ] B} (hf : a.dga.IsMap b f)
    (X) (u : P.packets T X →ₛₗ[σ] B)
    (hu : (P.packetGr T X).SDegree b.toGrade 0 u)
    (du : ∀ x, b.d (u x) = f (r.d (P.label T x))) :
    ∃ v : (S).V.obj X →ₛₗ[σ] B, ((S).V.str X).IsMap b v ∧
      (∀ x, v ((S).sections.app X x) = f x) ∧ (∀ x, v ((S).gen X x) = u x) := by
  rw [stage_eq]
  let e := (P.ext T r).tower.rel X
  let v := e.lift hf.lower (Down.lower u) hu.lower du
  exact ⟨Down.raise v.toAlgHom.toLinearMap,
    ⟨.of_lower v.degree, map_one v, map_mul v, v.commute⟩,
    e.lift_base hf.lower _ hu.lower du,
    e.lift_gen hf.lower _ hu.lower du⟩

lemma stage_internal {B : Type*} [Ring B] [Algebra K B] (g : Grade K B)
    (mult : ∀ t x y, g.scale t (x*y) = g.scale t x * g.scale t y)
    (X) (f : (S).V.obj X →ₛₗ[σ] B) (mf : ∀ x y, f (x*y) = f x * f y)
    (base : ∀ i x, a.Homog i x → g.Homog i (f ((S).sections.app X x)))
    (gen : ∀ i x, (P.packetGr T X).Homog i x → g.Homog (i+1) (f ((S).gen X x))) :
    ((S).internal.gr X).SDegree g 0 f := by
  refine .of_scale (fun t x => ?_)
  induction x using s.stage_induction T r X with
  | base x =>
    induction x using a.induction with
    | homog i x hx =>
      rw [base _ _ hx, internal_base T s r X hx, LinearMap.map_smulₛₗ,
        coe_umap, map_zpow₀]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  | gen x =>
    induction x using (P.packetGr T X).induction with
    | homog i x hx =>
      rw [gen _ _ hx, internal_gen T s r X hx, LinearMap.map_smulₛₗ,
        coe_umap, map_zpow₀]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | mul _ _ hx hy => rw [mf, mult, hx, hy, (S).internal.mul, mf]

end Family.Slot
end OAI.NumberTheory.Langlands.Hyper
