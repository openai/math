import OAI.RepresentationTheory.Graded.CofreeResolution
import OAI.RepresentationTheory.Graded.FilteredComparison
import OAI.RepresentationTheory.Graded.TensorActions

/-!
Equivariant Koszul resolutions and the transport of their comparison maps along changes of
coefficients.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest

namespace KoszulResolution
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

structure ResolutionComplex (R : DilationGroup N)
    {V : Type} [AddCommGroup V] [Module ℂ V] {D : Complex ℂ V}
    (s : DgAction (R.form True) D) where
  complex : Complex ℂ (R.cofree V)
  levels : complex.toGrading = tensorL R.levels D.toGrading
  compatibleAction : R.CompatibleAction complex (R.cofreeAct V)
  cofreeComparison : s.CofreeComparison compatibleAction (evalTensor 1)

structure HasResolutionComplex : Prop where
  get {N : Type} [Group N] (R : DilationGroup N)
      {V : Type} [AddCommGroup V] [Module ℂ V] {D : Complex ℂ V}
      (s : DgAction (R.form True) D) :
    Nonempty (ResolutionComplex R s)
  criterion {N : Type} [Group N] {R : DilationGroup N}
      {U V W : Type}
      [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
      [Module ℂ U] [Module ℂ V] [Module ℂ W]
      {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

      {s : DgAction (R.form True) D} {α : RationalRep R.O U} {fit : R.CompatibleAction C α} {l : U →ₗ[ℂ] V}
      (p : s.CofreeComparison fit l)
      {β : RationalRep R.O W} (w : R.CompatibleAction E β)
      {f : W →ₗ[ℂ] U} (hf : β.Intertwines α f)
      (ho : s.TwistingIdentity w (l ∘ₗ f)) :
    ChainCompatible E C f

variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

theorem chainCompatible_blank [Subsingleton N] {s : DgAction (R.form True) D}
    {α : RationalRep R.O U} {fit : R.CompatibleAction C α} {l : U →ₗ[ℂ] V}
      (h : s.TwistingIdentity fit l) :
    ChainCompatible C D l := by
  refine ⟨h.grade, fun u => ?_⟩
  obtain ⟨_, _, c, v, r⟩ := α.orbitExpansion u
  rw [h.d r]
  have (c : R.O) : R.tau True c = 0 :=
    DilationHom.tau_const True (.id R) (fun _ => Subsingleton.elim ..) c
  simp [this]

namespace ResolutionComplex

variable {s : DgAction (R.form True) D} (t : ResolutionComplex R s)
    (B : SemidirectProduct S R O) (ρ : RationalRep O V)

theorem fits : R.CompatibleAction t.complex (B.onN (B.cofreeAction ρ)) := by
  rw [SemidirectProduct.onN_cofreeAction]
  exact t.compatibleAction

theorem plenty : s.CofreeComparison (t.fits B ρ) (evalTensor 1) := by
  suffices ∀ α, α = R.cofreeAct V → ∀ h :
      R.CompatibleAction t.complex α, s.CofreeComparison h (evalTensor 1) from
    this _ (B.onN_cofreeAction ρ) (t.fits B ρ)
  rintro _ rfl
  exact fun _ => t.cofreeComparison

theorem compatibleDilation (fl : HasResolutionComplex) (hρ : EquivariantComplex D ρ)
    (c : ∀ g, s.Carries s (B.reductiveAction.forms True g) (ρ g)) :
    S.CompatibleAction t.complex (B.cofreeAction ρ) := by
  apply B.cofreeAction_compatibleAction ρ hρ t.levels t.compatibleAction
  intro g
  refine fl.criterion (t.plenty B ρ)
    ((t.fits B ρ).intertwinesAlong (B.reductiveAction.arrow g⁻¹)) (B.Maps_con _ g) ?_
  have e : (evalTensor 1 ∘ₗ B.onG (B.cofreeAction ρ) g) = (ρ g ∘ₗ evalTensor 1) :=
    LinearMap.ext (B.cofreeAction_readAt ρ g)
  rw [e]
  exact (t.plenty B ρ).toTwistingIdentity.intertwinesAlong ⟨_, B.reductiveAction.arrow g⁻¹⟩ (hρ g)
    (c g)

end ResolutionComplex

variable {L : SlotSystem J} {B : SemidirectProduct S R O} {K : KernelSystem (L.exteriorAction B)}
    {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

abbrev Actions (B : SemidirectProduct S R O) (K : KernelSystem (L.exteriorAction B)) :=
  ∀ x d, DgAction ((L.dilationGroup2 R x).form True) (K.obj x d).cx

structure CompatibleActions (s : Actions B K) : Prop where
  compatibleMap (x d) : (s x d).RestrictsToBimodule (K.bimoduleActions x d)
  act (x d) (g) :
    (s x d).Carries (s x d) ((L.split2 B x).reductiveAction.forms True g) (K.act x d g)
  map {x y : J} {f : x ⟶ y} (hf : Active f) (d) :
    (s x d).Carries (s y d) ((L.transition2 R hf).forms True) (chainMap (K.map hf d))
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
      (c : Cuts p q) {i j k} (w : ChargeSplit i j k) :
    ∃ t : DgAction ((L.dilationGroup2 R x).form True)
        (tensorCx (K.obj a j).cx (K.obj b k).cx),
      (L.productDiagram2 R c).TensorActionCompatible (s a j) (s b k) t ∧
      (s x i).Carries t id (chainMap (K.split c w))

variable (fl : HasResolutionComplex) {s : Actions B K} (r : CompatibleActions s)
    (t : ∀ x d, ResolutionComplex (L.dilationGroup2 R x) (s x d))

abbrev nAct (B : SemidirectProduct S R O) (K : KernelSystem (L.exteriorAction B)) (x d) :
    RationalRep (L.dilationGroup2 R x).O (L.restriction R K.toChargedSystem x d) :=
  (L.split2 B x).onN (L.chargedSystemAct B K.toDoubled x d)

theorem fits (x d) :
    (L.dilationGroup2 R x).CompatibleAction (t x d).complex (nAct B K x d) :=
  (t x d).fits _ _

theorem plenty (x d) : (s x d).CofreeComparison (fits t x d) (evalTensor 1) :=
  (t x d).plenty _ _

theorem unit (he : IsEmpty (Slot x)) :
    ChainCompatible (t x false).complex (𝟙_ Cochain).cx (L.restrictionUnit R K.toChargedSystem
        he) := by
  have := L.empty_of_empty he
  rw [show L.restrictionUnit R K.toChargedSystem he = chainMap (K.unit he) ∘ₗ evalTensor 1 from
    LinearMap.ext (L.restrictionUnit_comparisonMap R K.toChargedSystem he)]
  exact (chainCompatible_map _).comp (chainCompatible_blank (plenty t x false).toTwistingIdentity)

include fl r in
theorem chainCompatibleMap (hf : Active f) (d) :
    ChainCompatible (t x d).complex (t y d).complex (L.restrictionMap R K.toChargedSystem hf
        d) := by
  refine fl.criterion (plenty t y d)
    ((fits t x d).intertwinesAlong (L.transition2 R hf).arrow) ?_ ?_
  · intro n
    exact L.restrictionMap_act B K.toDoubled hf d ((L.split2 B y).inc n)
  · rw [show evalTensor 1 ∘ₗ L.restrictionMap R K.toChargedSystem hf d =
        chainMap (K.map hf d) ∘ₗ evalTensor 1 from
      LinearMap.ext (L.restrictionMap_comparisonMap R K.toChargedSystem hf d)]
    exact (plenty t x d).toTwistingIdentity.intertwinesAlong (L.transition2 R hf)
      (chainCompatible_map _) (r.map hf d)

theorem chainCompatiblePair (fl : HasResolutionComplex)
    {U' V' W' : Type}
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module ℂ U'] [Module ℂ V'] [Module ℂ W']
    {C' : Complex ℂ U'} {D' : Complex ℂ V'} {E' : Complex ℂ W'}
    {s : DgAction (R.form True) C'} {a : DgAction (R'.form True) D'}
    {b : DgAction (S'.form True) E'} {t : DgAction (R.form True) (tensorCx D' E')}
    {α β γ} {u : R.CompatibleAction C α} {v : R'.CompatibleAction D β} {w : S'.CompatibleAction E γ}
    {l : U →ₗ[ℂ] U'} {m : V →ₗ[ℂ] V'} {n : W →ₗ[ℂ] W'}
    (p : s.TwistingIdentity u l) (q : a.CofreeComparison v m) (r : b.CofreeComparison w n)
    (k : ProductDiagram R R' S') (h : k.TensorActionCompatible a b t)
    {g : U' →ₗ[ℂ] V' ⊗[ℂ] W'} (hg : ChainCompatible C' (tensorCx D' E') g)
    (c : s.Carries t id g)
    (f : U →ₗ[ℂ] V ⊗[ℂ] W) (hf : α.Intertwines (k.pair β γ) f)
    (e : ∀ x, TensorProduct.map m n (f x) = g (l x)) :
    ChainCompatible C (tensorCx D E) f := by
  refine fl.criterion (k.cofreeComparison h q r) u hf ?_
  rw [show TensorProduct.map m n ∘ₗ f = g ∘ₗ l from LinearMap.ext e]
  exact p.carry hg c

def resolveSystem :
    ChargedSystem.ChangeDifferential (ChargedSystem.tensorWithDiagram
        (L.regularDiagram2 R) K.toChargedSystem) where
  cx x d := (t x d).complex
  grading x d := (t x d).levels
  map := chainCompatibleMap fl r t
  unit := KoszulResolution.unit t
  split c i j k w := by
    obtain ⟨seat, h, carries⟩ := r.split c w
    exact chainCompatiblePair fl (plenty t _ _).toTwistingIdentity (plenty t _ _) (plenty t _ _)
      _ h (chainCompatible_map _) carries (L.restrictionSplit R K.toChargedSystem c w)
      (fun n => L.restrictionSplit_act B K.toDoubled c w ((L.split2 B _).inc n))
      (L.restrictionSplit_comparisonMap R K.toChargedSystem c w)

def chargedSystem : ChargedSystem.Doubled L S.O where
  toChargedSystem := ChargedSystem.changeDifferential (resolveSystem fl r t)
  act := L.chargedSystemAct B K.toDoubled
  act_map := L.restrictionMap_act B K.toDoubled
  act_split := L.restrictionSplit_act B K.toDoubled

def koszulComparison : KoszulComparison B (chargedSystem fl r t) K where
  compatibleAction x d :=
    (t x d).compatibleDilation (L.split2 B x) (K.act x d) fl (K.equivariantComplex x d) (r.act x d)
  action := s
  matchesDgAction := r.compatibleMap
  comparisonMap _ _ := evalTensor 1
  twistingIdentity x d := (plenty t x d).toTwistingIdentity
  equi x d := (L.split2 B x).cofreeAction_readAt (K.act x d)
  map := L.restrictionMap_comparisonMap R K.toChargedSystem
  unit := L.restrictionUnit_comparisonMap R K.toChargedSystem
  split := L.restrictionSplit_comparisonMap R K.toChargedSystem

theorem cofreeComparison : (koszulComparison fl r t).CofreeComparison :=
  fun x d => plenty t x d

include fl r in
theorem build :
    ∃ X : ChargedSystem.Doubled L S.O, ∃ v : KoszulComparison B X K, v.CofreeComparison ∧
      CompatibleActions (B := B) v.action :=
  let t x d := Classical.choice (fl.get _ (s x d))
  ⟨_, koszulComparison fl r t, cofreeComparison fl r t, r⟩

end KoszulResolution

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest

namespace KoszulResolution
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

structure LocalComparison (R : DilationGroup N) (E D : Cochain) where
  action : DgAction (R.form True) D.cx
  α : RationalRep R.O E
  compatibleAction : R.CompatibleAction E.cx α
  map : E →ₗ[ℂ] D
  cofreeComparison : action.CofreeComparison compatibleAction map

structure Reflects {E D E' D' : Cochain} (p : LocalComparison R E D) (q : LocalComparison R E' D')
    (f : E ⟶ E') (g : D ⟶ D') : Prop where
  equi : p.α.Intertwines q.α (chainMap f)
  dgAction : p.action.Carries q.action id (chainMap g)
  comm (x : E) : q.map (chainMap f x) = chainMap g (p.map x)

def ReductiveActionWE {E E' E'' : Cochain} (f : E ⟶ E') (g : E ⟶ E'') : Prop :=
  Function.Bijective (fun x : Morita.Cohomology E => ((mapH f).map x, (mapH g).map x))

structure Transport : Prop where
  single {N : Type} [Group N] {R : DilationGroup N} (pos : R.Positive)
      {E D E' D' : Cochain} {p : LocalComparison R E D} {q : LocalComparison R E' D'} {f g}
      (h : Reflects p q f g) :
    CochainMap.QuasiIso g → CochainMap.QuasiIso f
  pair {N : Type} [Group N] {R : DilationGroup N} (pos : R.Positive)
      {E D E' D' E'' D'' : Cochain} {p : LocalComparison R E D} {q : LocalComparison R E' D'}
      {r : LocalComparison R E'' D''} {f g f' g'}
      (h : Reflects p q f g) (k : Reflects p r f' g') :
    ReductiveActionWE g g' → ReductiveActionWE f f'

/-- `DgAction` restriction. -/
def HasPull : Prop :=
  ∀ {N N' : Type} [Group N] [Group N'] {R : DilationGroup N} {R' : DilationGroup N'}
    (r : DilationHom R R') (D : Cochain) (s : DgAction (R.form True) D.cx),
  ∃ t : DgAction (R'.form True) D.cx, ∀ a d, t.action a d = s.action (r.forms True a) d

/-- Transport across an isomorphism of rays. -/
def Invertible (r : DilationHom R R') : Prop :=
  ∃ s : DilationHom R' R, s.comp r = .id _ ∧ r.comp s = .id _

theorem pull_bij {r : DilationHom R R'} (h : Invertible r) :
    Function.Bijective r.pull := by
  obtain ⟨s, h₁, h₂⟩ := h
  exact ⟨Function.LeftInverse.injective (g := s.pull) (by
      intro x; rw [← DilationHom.pull_comp, h₂, DilationHom.pull_id]),
    fun x => ⟨s.pull x,by rw [← DilationHom.pull_comp,h₁,DilationHom.pull_id]⟩⟩

theorem reflects_swap (hp : HasPull) (r : DilationHom R R') (hr : Invertible r)
    {E D E' D' : Cochain} (p : LocalComparison R' E D) (q : LocalComparison R E' D') {f : E ⟶ E'}
      {g : D ⟶ D'}
    (equi : (p.α.along _ r.arrow.reg).Intertwines q.α (chainMap f))
    (seat : p.action.Carries q.action (r.forms True) (chainMap g))
    (comm : ∀ x, q.map (chainMap f x) = chainMap g (p.map x)) :
    ∃ w : LocalComparison R E D, Reflects w q f g := by
  have hb := pull_bij hr
  obtain ⟨s, h₁, h₂⟩ := hr
  obtain ⟨t, e⟩ := hp s D p.action
  have c : p.action.Carries t (r.forms True) LinearMap.id := by
    intro a d
    rw [e, ← DilationHom.forms_comp, h₂, DilationHom.forms_id]; rfl
  refine ⟨⟨t, _, p.compatibleAction.intertwinesAlong r.arrow, p.map,
      p.cofreeComparison.intertwinesAlong r (ChainCompatible.id _) c Function.bijective_id hb⟩, equi, ?_, comm⟩
  change t.Carries _ _ _
  intro a d
  rw [e, seat, ← DilationHom.forms_comp, h₁, DilationHom.forms_id]; rfl

variable {L : SlotSystem J} {B : SemidirectProduct S R O} {K : KernelSystem (L.exteriorAction B)}
    {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

theorem invertible (R : DilationGroup N) (hf : Active f)
    (h : Function.Bijective (L.targetSlot hf)) :
    Invertible (L.transition2 R hf) := by
  let e := Equiv.ofBijective _ h
  let r : DilationHom (L.dilationGroup R x) (L.dilationGroup R y) :=
    ⟨_, .pi fun i => .eval _ (e.symm i)⟩
  exact ⟨r.twice,
    DilationHom.ext fun n => Prod.ext
      (funext fun i => congrArg n.1 (e.apply_symm_apply i))
      (funext fun i => congrArg n.2 (e.apply_symm_apply i)),
    DilationHom.ext fun n => Prod.ext
      (funext fun i => congrArg n.1 (e.symm_apply_apply i))
      (funext fun i => congrArg n.2 (e.symm_apply_apply i))⟩

variable {X : ChargedSystem.Doubled L S.O} (v : KoszulComparison B X K)
    (pl : v.CofreeComparison) (r : CompatibleActions (B := B) v.action)

def point (pl : v.CofreeComparison) (x : J) (d) :
    LocalComparison (L.dilationGroup2 R x) (X.obj x d) (K.obj x d) :=
  ⟨v.action x d, _, (L.split2 B x).compatibleAction (v.compatibleAction x d), v.comparisonMap x d,
      pl x d⟩

include pl r

theorem preserves_quasiIso (hp : HasPull) (tr : Transport)
    (hf : Active f) (h : Function.Bijective (L.targetSlot hf)) (d) :
    CochainMap.QuasiIso (K.map hf d) → CochainMap.QuasiIso (X.map hf d) := by
  obtain ⟨w, hw⟩ := reflects_swap hp (L.transition2 R hf) (invertible R hf h)
    (point v pl x d) (point v pl y d) (f := X.map hf d) (g := K.map hf d)
    (fun n => X.act_map hf d ((L.split2 B y).inc n)) (r.map hf d) (v.map hf d)
  exact tr.single (L.split2 B y).positive hw

theorem split (c : Cuts p q) {i j k} (w : ChargeSplit i j k) :
    ∃ t : LocalComparison (L.dilationGroup2 R x)
        (X.obj a j ⊗ X.obj b k) (K.obj a j ⊗ K.obj b k),
      Reflects (point v pl x i) t (X.split c w) (K.split c w) := by
  obtain ⟨s, hs, carries⟩ := r.split c w
  exact ⟨⟨s, _, _, _, (L.productDiagram2 R c).cofreeComparison hs (pl a j) (pl b k)⟩,
    fun n => X.act_split c w ((L.split2 B x).inc n),
    carries, v.split c w⟩

theorem segal (tr : Transport) (h : K.toChargedSystem.Segal) : X.toChargedSystem.Segal where
  unmarked_quasiIso {x} _ _ _ _ c := by
    obtain ⟨_, w⟩ := split v pl r c .unmarked
    exact tr.single (L.split2 B x).positive w (h.unmarked_quasiIso c)
  marked {x} _ _ _ _ c := by
    obtain ⟨_, w⟩ := split v pl r c .left
    obtain ⟨_, y⟩ := split v pl r c .right
    exact tr.pair (L.split2 B x).positive w y (h.marked c)

omit pl r

theorem cofreeComplex (fill : HasResolutionComplex) (hp : HasPull) (tr : Transport)
    (L : SlotSystem J) (B : SemidirectProduct S R O)
    (hr : ∀ K : KernelSystem (L.exteriorAction B), ∃ s : Actions B K, CompatibleActions s) :
    HasKoszulResolution L B := by
  intro K
  obtain ⟨s, r⟩ := hr K
  obtain ⟨X, v, pl, r⟩ := build fill r
  exact ⟨X, v, pl, segal v pl r tr, preserves_quasiIso v pl r hp tr⟩

end KoszulResolution

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest
namespace KoszulResolution

variable {N G P : Type} [Group N] [Group G] [Group P]
  {R : DilationGroup N} {O : CoordinateRing G} {S : DilationGroup P}

theorem fill : HasResolutionComplex where
  get _ _ _ _ _ s := ⟨⟨s.cofreeResolution, rfl, s.compatible_cofreeResolution, s.cofreeComparison⟩⟩
  criterion p _ w _ hf ho := (p.chainCompatible_iff w hf).mpr ho

theorem transport : Transport where
  single pos _ _ _ _ p q f g h e :=
    (p.cofreeComparison.quasiIso q.cofreeComparison pos h.equi h.comm
      (chainCompatible_map f) ⟨chainCompatible_map g, e⟩).quasi
  pair pos _ _ _ _ _ _ p q r f g f' g' h k e :=
    p.cofreeComparison.pair q.cofreeComparison r.cofreeComparison pos h.equi k.equi
      h.comm k.comm (chainCompatible_map f) (chainCompatible_map f')
      (chainCompatible_map g) (chainCompatible_map g') e

theorem hasPull : HasPull := by
  intro _ _ _ _ _ _ r _ s
  exact ⟨s.pull (r.dforms True), fun _ _ => rfl⟩

theorem compatibleActions (L : SlotSystem J) (B : SemidirectProduct S R O)
    (K : KernelSystem (L.exteriorAction B)) : ∃ s : Actions B K, CompatibleActions s := by
  let s : Actions B K := fun x d => (K.bimoduleActions x d).toDgAction
  have m : ∀ x d, (s x d).RestrictsToBimodule (K.bimoduleActions x d) := fun x d =>
    (K.bimoduleActions x d).toDgAction_restrictsToBimodule
  exact ⟨s, {
    compatibleMap := m
    act _ _ := K.carries_act (m _ _)
    map hf _ := K.carries_map (m _ _) (m _ _) hf
    split c _ _ _ w :=
      ⟨_, ProductDiagram.tensorActionCompatible _ _ _, K.carries_split (m _ _) (m _ _) (m _ _) c w⟩
  }⟩

theorem cofreeComplexKoszulComparison (L : SlotSystem J) (B : SemidirectProduct S R O) :
    HasKoszulResolution L B :=
  cofreeComplex fill hasPull transport L B (compatibleActions L B)

end KoszulResolution

end

end OAI.RepresentationTheory.Graded
