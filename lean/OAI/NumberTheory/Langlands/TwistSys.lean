module

public import OAI.NumberTheory.Langlands.TwistBy
public import OAI.NumberTheory.Langlands.Hyper.Internal.Upper.Last

/-!
# Twisting coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Finite dimensional complex coefficient, with **right** action
(i.e. left action by inverse). No continuity requirement. -/
structure HeckeLFunctions.Twist (Γ : Type) [Group Γ] where
  space : Type
  [group : NormedAddCommGroup space]
  [normed : NormedSpace ℂ space]
  [finite : FiniteDimensional ℂ space]
  act : Γ → space →L[ℂ] space
  one : act 1 = .id _ _
  mul (g h) : act (g*h) = (act h).comp (act g)

variable {Γ : Type} [Group Γ]

namespace HeckeLFunctions.Twist

attribute [instance] group normed finite

instance : CoeSort (Twist Γ) Type := ⟨space⟩

variable (E : Twist Γ)

/-- Action on a twist of X, given a linear action on X. -/
def fixed {X : Type*} [AddCommGroup X] [Module ℂ X] (a : Γ → X →ₗ[ℂ] X) :
    Submodule ℂ (TwistBy E X) where
  carrier := {x | ∀ g, TwistBy.map (E.act g) (a g) x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' hx hy g := by rw [map_add,hx g,hy g]
  smul_mem' _ _ hx g := by rw [map_smul,hx g]

lemma mem_fixed {X : Type*} [AddCommGroup X] [Module ℂ X]
    (a : Γ → X →ₗ[ℂ] X) (x) :
    x ∈ E.fixed a ↔ ∀ g l, a g (x (l.comp (E.act g))) = x l :=
  forall_congr' fun _ => ⟨fun h => DFunLike.congr_fun h, fun h => LinearMap.ext h⟩

end HeckeLFunctions.Twist

open HeckeLFunctions Hyper

namespace TwistBy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Twist a single map. -/
def post (f : X →ₗ[ℂ] Y) : TwistBy E X →ₗ[ℂ] TwistBy E Y :=
  TwistBy.map (.id _ _) f

@[simp] lemma post_apply (f : X →ₗ[ℂ] Y) (x : TwistBy E X) (l) :
    post f x l = f (x l) := rfl

lemma post_single (f : X →ₗ[ℂ] Y) (e : E) (x) :
    post f (single e x) = single e (f x) := map_single ..

variable [FiniteDimensional ℂ E] (E)

def gr (a : Grade ℂ X) : Grade ℂ (TwistBy E X) where
  scale t := post (a.scale t)
  spanning p hom add x := by
    refine TwistBy.induction x (fun e y => ?_) add
    induction y using a.induction with
    | homog i y hy =>
      exact hom i _ fun t => by rw [post_single,hy,map_smul]
    | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

lemma homog (a : Grade ℂ X) (i x) :
    (gr E a).Homog i x ↔ ∀ l, a.Homog i (x l) :=
  ⟨fun h l t => DFunLike.congr_fun (h t) l,fun h t => LinearMap.ext fun l => h l t⟩

lemma degree {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {a : Grade ℂ X} {b : Grade ℂ Y} {i} {f} (hf : a.Degree b i f) (u : E →L[ℂ] F) :
    (gr E a).Degree (gr F b) i (map u f) :=
  fun t x => LinearMap.ext fun l => hf t (x (l.comp u))

def dg (a : DG ℂ X) : DG ℂ (TwistBy E X) where
  toGrade := gr E a.toGrade
  d := post a.d
  degree_d := degree E a.degree_d _
  dd x := LinearMap.ext fun l => a.dd (x l)

end TwistBy

namespace Hyper

open CategoryTheory

variable {C D : Type 1} [SmallCategory C] [SmallCategory D]

/-- Group grading on a category. -/
structure Tag (Γ : Type) [Group Γ] (C : Type 1) [SmallCategory C] where
  tag {X Y : C} (u : X ⟶ Y) : Γ
  id (X) : tag (𝟙 X) = 1
  comp {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z) : tag (u ≫ v) = tag v * tag u

namespace Tag

variable (τ : Tag Γ C) (E : Twist Γ)

/-- Twist of a system. -/
abbrev sys (L : Sys ℂ C) : Sys ℂ C where
  obj X := TwistBy E (L.obj X)
  res u := TwistBy.map (E.act (τ.tag u)) (L.res u)
  res_id X := by rw [τ.id,E.one,L.res_id]; rfl
  res_comp u v x := by
    rw [τ.comp,E.mul,show L.res (u ≫ v) = (L.res u).comp (L.res v)
      from LinearMap.ext (L.res_comp u v)]
    rfl

variable {L M : Sys ℂ C}

def hom (f : L.Hom M) : (τ.sys E L).Hom (τ.sys E M) :=
  .mk (fun X => TwistBy.post (f.app X))
    (fun u _ => LinearMap.ext fun _ => f.natural u _)

abbrev coeff (V : Coeff ℂ C) : Coeff ℂ C where
  toSys := τ.sys E V.toSys
  dg X := TwistBy.dg E (V.dg X)
  degree_res u := TwistBy.degree E (V.degree_res u) _
  d_res u _ := LinearMap.ext fun _ => V.d_res u _

variable {V W : Coeff ℂ C} {i : ℤ}

def cycle (f : Cycle V W i) : Cycle (τ.coeff E V) (τ.coeff E W) i :=
  .mk (fun X => TwistBy.post (f.app X))
    (fun u _ => LinearMap.ext fun _ => f.natural u _)
    (fun X => TwistBy.degree E (f.degree X) _)
    (fun X _ => LinearMap.ext fun _ => f.comm X _)

/-- Map placing a single system. -/
def place (f : Cycle (L.single 0) V i) :
    Cycle ((τ.sys E L).single 0) (τ.coeff E V) i :=
  .mk (fun X => TwistBy.post (f.app X))
    (fun u _ => LinearMap.ext fun _ => f.natural u _)
    (fun X t x => LinearMap.ext fun l => f.degree X t (x l))
    (fun X x => LinearMap.ext fun l => f.comm X (x l))

def internal (a : Internal V) : Internal (τ.coeff E V) where
  gr X := TwistBy.gr E (a.gr X)
  res u := TwistBy.degree E (a.res u) _
  spin X t := TwistBy.degree E (a.spin X t) _
  d X := TwistBy.degree E (a.d X) _

lemma upper {a : Internal V} (h : a.Upper) : (τ.internal E a).Upper :=
  fun _ _ _ _ hx hy lt => LinearMap.ext fun l =>
    h ((TwistBy.homog E _ _ _).mp hx l) ((TwistBy.homog E _ _ _).mp hy l) lt

lemma pres {a : Internal V} {b : Internal W} {f : Cycle V W i} (hf : a.Pres b f) :
    (τ.internal E a).Pres (τ.internal E b) (τ.cycle E f) :=
  fun X => TwistBy.degree E (hf X) _

variable {Δ : Type} [Group Δ] (σ : Tag Δ D) (F : Twist Δ)
  {ψ : D ⥤ C}

/-- Compatibility for pullback on twists. -/
def Fits (ψ : D ⥤ C) (u : E →L[ℂ] F) : Prop :=
  ∀ ⦃X Y : D⦄ (v : X ⟶ Y), (F.act (σ.tag v)).comp u =
    u.comp (E.act (τ.tag (ψ.map v)))

variable {τ σ E F}
namespace Fits

variable {u : E →L[ℂ] F} (h : τ.Fits E σ F ψ u)

include h

theorem natural
    {X Y : D} (v : X ⟶ Y) (l : F →L[ℂ] ℂ) :
    (l.comp (F.act (σ.tag v))).comp u =
      (l.comp u).comp (E.act (τ.tag (ψ.map v))) :=
  congrArg (fun m => l.comp m) (h v)

def hom {M : Sys ℂ D} (f : (L.pull ψ).Hom M) :
    ((τ.sys E L).pull ψ).Hom (σ.sys F M) :=
  .mk (fun X => TwistBy.map u (f.app X))
    (fun v x => LinearMap.ext fun l =>
      (congrArg (fun k => M.res v (f.app _ (x k))) (h.natural v l)).trans (f.natural v _))

def cycle {W : Coeff ℂ D} (f : Cycle (V.pull ψ) W i) :
    Cycle ((τ.coeff E V).pull ψ) (σ.coeff F W) i :=
  .mk (fun X => TwistBy.map u (f.app X))
    (fun v x => LinearMap.ext fun l =>
      (congrArg (fun k => W.res v (f.app _ (x k))) (h.natural v l)).trans (f.natural v _))
    (fun X => TwistBy.degree E (f.degree X) _)
    (fun X _ => LinearMap.ext fun _ => f.comm X _)

end Fits

/-- Evaluating where the local system is trivialized. -/
def Plain (τ : Tag Γ C) (ψ : D ⥤ C) : Prop :=
  ∀ ⦃X Y : D⦄ (v : X ⟶ Y), τ.tag (ψ.map v) = 1

namespace Plain

variable (h : τ.Plain ψ)
include h

lemma res (L : Sys ℂ C) {X Y : D} (v : X ⟶ Y) (x l) :
    (τ.sys E L).res (ψ.map v) x l = L.res (ψ.map v) (x l) := by
  change L.res _ (x (l.comp (E.act (τ.tag (ψ.map v))))) = _
  rw [h v,E.one]; rfl

def eval (l : E →L[ℂ] ℂ) (L : Sys ℂ C) :
    ((τ.sys E L).pull ψ).Hom (L.pull ψ) :=
  .mk (fun _ => LinearMap.applyₗ l)
    (fun v x => (h.res L v x l).symm)

def atL (l : E →L[ℂ] ℂ) (V : Coeff ℂ C) :
    Cycle ((τ.coeff E V).pull ψ) (V.pull ψ) 0 :=
  .mk (fun _ => LinearMap.applyₗ l)
    (fun v x => (h.res _ v x l).symm)
    (fun _ => Grade.degree_zero_iff.mpr fun _ _ => rfl)
    (fun _ _ => rfl)

def pure (e : E) (V : Coeff ℂ C) :
    Cycle (V.pull ψ) ((τ.coeff E V).pull ψ) 0 :=
  .mk (fun _ => TwistBy.single e)
    (fun v x => LinearMap.ext fun l =>
      (h.res _ v (TwistBy.single e x) l).trans (map_smul _ _ x))
    (fun _ => Grade.degree_zero_iff.mpr fun _ _ => TwistBy.post_single ..)
    (fun _ _ => TwistBy.post_single ..)

variable {J : GrothendieckTopology D}

lemma decomp {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ E)
    (x : AbsH J ((τ.coeff E V).pull ψ)) :
    ∑ i, H.post (h.pure (b i) V) (H.post (h.atL (PTensor.coeff b i) V) x) = x := by
  simp only [H.post_post]
  let W := (τ.coeff E V).pull ψ
  let f : Cycle W W 0 →ₗ[ℂ] AbsH J W :=
    { toFun := fun g => H.post g x
      map_add' _ _ := by rw [H.post_add]; rfl
      map_smul' _ _ := by rw [H.post_smul]; rfl }
  let k i : Cycle W W 0 := (h.pure (b i) V).comp (h.atL (PTensor.coeff b i) V)
  have e : ∑ i, k i = Cycle.id W := by
    refine Cycle.ext fun X t => ?_
    let g : Cycle W W 0 →ₗ[ℂ] W.obj X :=
      { toFun := fun c => c.app X t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change g _ = t
    rw [map_sum]
    exact TwistBy.sum_single b t
  change ∑ i, f (k i) = _
  rw [← map_sum,e]
  exact H.post_id x

lemma ext {x y : AbsH J ((τ.coeff E V).pull ψ)}
    (e : ∀ l, H.post (h.atL l V) x = H.post (h.atL l V) y) : x = y := by
  rw [← h.decomp (Module.finBasis ℂ E) x]
  simp_rw [e]
  exact h.decomp _ _

lemma top_iff {a : Internal V} (u : a.Upper) (i x) :
    x ∈ ((τ.upper E u).pull ψ).top J i ↔
      ∀ l, H.post (h.atL l V) x ∈ (u.pull ψ).top J i := by
  constructor
  · exact fun hx l => Internal.Upper.post_top _ _
      (fun _ => Grade.degree_zero_iff.mpr fun _ _ => rfl) hx
  · intro hx
    rw [← h.decomp (Module.finBasis ℂ E) x]
    exact Submodule.sum_mem _ fun _ _ => Internal.Upper.post_top _ _
      (fun _ => Grade.degree_zero_iff.mpr fun _ _ => TwistBy.post_single ..) (hx _)

end Plain
end Tag
end Hyper
end OAI.NumberTheory.Langlands
