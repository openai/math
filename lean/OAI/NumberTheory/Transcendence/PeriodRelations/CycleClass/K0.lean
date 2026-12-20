module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull

import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import Mathlib.GroupTheory.FreeAbelianGroup


public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

/-- Small-stalk modules. -/
abbrev SheafM (X : Scheme.{0}) := ModSh.{0,0,0} X.𝒪

universe u
variable {X Y Z : Scheme.{0}}

/-- A short exact sequence. Same fields as `ModSh.ShortExact` (without the cohomology import). -/
structure SES {M N P : SheafM X} (i : M.Hom N) (p : N.Hom P) : Prop where
  inj (x : X) : Function.Injective (i x)
  exact (x : X) : Function.Exact (i x) (p x)
  surj (x : X) : Function.Surjective (p x)

open FreeAbelianGroup in
private def rels (q : SheafM X → Prop) : AddSubgroup (FreeAbelianGroup (Subtype q)) :=
  AddSubgroup.closure {a | ∃ (M N P : Subtype q) (i : M.val.Hom N.val) (p : N.val.Hom P.val),
    SES i p ∧ of N - (of M + of P) = a}

structure KCarrier where
  type : Type 1
  group : AddCommGroup type

def kCarrier (q : SheafM X → Prop) : KCarrier where
  type := FreeAbelianGroup (Subtype q) ⧸ rels q
  group := inferInstance

/-- Grothendieck group on modules in a given class, with short exact sequence relations. -/
@[expose] def KGroup (q : SheafM X → Prop) : Type 1 :=
  (kCarrier q).type

namespace KGroup

variable {q q' : SheafM X → Prop} {M N P : SheafM X}

instance : AddCommGroup (KGroup q) :=
  (kCarrier q).group

private def quot (q : SheafM X → Prop) : FreeAbelianGroup (Subtype q) →+ KGroup q :=
  QuotientAddGroup.mk' (rels q)

/-- The class of a module. -/
def mk (q : SheafM X → Prop) (h : q M) : KGroup q :=
  quot q (FreeAbelianGroup.of ⟨M,h⟩)

lemma relation {i : M.Hom N} {p : N.Hom P} (h : SES i p)
    (q : SheafM X → Prop) (hm : q M) (hn : q N) (hp : q P) :
    mk q hn = mk q hm + mk q hp := by
  rw [← sub_eq_zero]
  unfold mk
  rw [← map_add, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure ⟨⟨_,hm⟩, ⟨_,hn⟩, ⟨_,hp⟩, i, p, h, rfl⟩)

@[elab_as_elim]
lemma induction {C : KGroup q → Prop} (x : KGroup q) (zero : C 0)
    (mk : ∀ (M) (h : q M), C (mk q h))
    (add : ∀ x y, C x → C y → C (x + y))
    (neg : ∀ x, C x → C (-x)) : C x := by
  refine QuotientAddGroup.induction_on x fun a => ?_
  induction a using FreeAbelianGroup.induction_on with
  | zero => exact zero
  | of m => exact mk m.1 m.2
  | neg _ ih => exact neg _ ih
  | add _ _ ih ih' => exact add _ _ ih ih'

variable {A : Type u} [AddCommGroup A]

lemma hom_ext {f g : KGroup q →+ A} (h : ∀ (M) (hm : q M), f (mk q hm) = g (mk q hm)) :
    f = g := by
  apply AddMonoidHom.ext
  intro x
  induction x using KGroup.induction with
  | zero => rw [map_zero, map_zero]
  | mk => apply h
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih']
  | neg _ ih => rw [map_neg, map_neg, ih]

section lift

variable (f : ∀ M, q M → A)
variable (h : ∀ {M N P} {i : M.Hom N} {p : N.Hom P},
  SES i p → ∀ (hm : q M) (hn : q N) (hp : q P), f N hn = f M hm + f P hp)

/-- Universal property. -/
def lift : KGroup q →+ A :=
  QuotientAddGroup.lift (rels q) (FreeAbelianGroup.lift (fun x => f x.1 x.2)) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨M,N,P,i,p,e,rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add]
    simpa using sub_eq_zero.mpr (h e M.2 N.2 P.2))

@[simp] lemma lift_mk (hm : q M) : lift f @h (mk q hm) = f M hm :=
  FreeAbelianGroup.lift_apply_of _ _

end lift

def inclusion (le : q ≤ q') : KGroup q →+ KGroup q' :=
  lift (fun _ hm => mk q' (le _ hm)) (fun e _ _ _ => relation e q' ..)

@[simp] lemma inclusion_mk (le : q ≤ q') (hm : q M) :
    inclusion le (mk q hm) = mk q' (le _ hm) :=
  by simp only [inclusion, lift_mk]

lemma mk_zero (hm : q M) (h : ∀ x : X, Subsingleton (M x)) :
    mk q hm = 0 := by
  have e : SES (0 : M.Hom M) (0 : M.Hom M) := {
    inj _ _ _ _ := Subsingleton.elim _ _
    exact _ _ := ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
    surj _ _ := ⟨0, Subsingleton.elim _ _⟩
  }
  exact add_left_cancel ((relation e q hm hm hm).symm.trans (add_zero _).symm)

lemma mk_bij (h0 : q (X.𝒪.free Empty))
    (hm : q M) (hn : q N) (f : M.Hom N) (hf : ∀ x, Function.Bijective (f x)) :
    mk q hm = mk q hn := by
  have h : ∀ x, Subsingleton (X.𝒪.free Empty x) := fun _ => inferInstance
  have e : SES f (0 : N.Hom (X.𝒪.free Empty)) := {
    inj x := (hf x).injective
    exact x y := ⟨fun _ => (hf x).surjective y, fun _ => Subsingleton.elim _ _⟩
    surj _ _ := ⟨0, Subsingleton.elim _ _⟩
  }
  rw [relation e q hm hn h0, mk_zero h0 h, add_zero]

end KGroup

lemma SES.prod (M N : SheafM X) : SES (M.inl N) (M.snd N) where
  inj _ _ _ h := congrArg Prod.fst h
  exact _ z := ⟨fun h => ⟨z.1, Prod.ext rfl h.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩
  surj _ y := ⟨⟨0, y⟩, rfl⟩

lemma SES.twist {M N P : SheafM X} {i : M.Hom N} {p : N.Hom P} (h : SES i p) (L : X.Line) :
    SES (i.twist L) (p.twist L) :=
  ⟨h.inj, h.exact, h.surj⟩

/-- Grothendieck group of finite locally free modules, i.e. vector bundles. -/
abbrev K0 (X : Scheme.{0}) := KGroup (fun M : SheafM X => M.VB)

/-- Grothendieck group of locally finitely presented modules. On a Noetherian scheme this is
G₀, defined via coherent sheaves. -/
abbrev G0 (X : Scheme.{0}) := KGroup (fun M : SheafM X => M.FP)

namespace K0

abbrev mk {M : SheafM X} (h : M.VB) : K0 X := KGroup.mk _ h

lemma relation {M N P : SheafM X} {i : M.Hom N} {p : N.Hom P} (h : SES i p)
    (hm : M.VB) (hn : N.VB) (hp : P.VB) : mk hn = mk hm + mk hp :=
  KGroup.relation h _ ..

lemma mk_bij {M N : SheafM X} (hm : M.VB) (hn : N.VB) (f : M.Hom N)
    (hf : ∀ x, Function.Bijective (f x)) : mk hm = mk hn :=
  KGroup.mk_bij (q := ModSh.VB) (X.𝒪.vb_free _) hm hn f hf

lemma mk_equiv {M N : SheafM X} (hm : M.VB) (hn : N.VB) (e : M.Equiv N) :
    mk hm = mk hn :=
  mk_bij hm hn e.toHom fun x => (e x).bijective

def twist (L : X.Line) : K0 X →+ K0 X :=
  KGroup.lift (fun M h => mk ((show M.VB from h).twist L))
    (fun h _ _ _ => relation (h.twist L) ..)

@[simp] lemma twist_mk (L : X.Line) {M : SheafM X} (hm : M.VB) :
    twist L (mk hm) = mk (hm.twist L) :=
  KGroup.lift_mk ..

end K0

namespace G0

abbrev mk {M : SheafM X} (h : M.FP) : G0 X := KGroup.mk _ h

lemma relation {M N P : SheafM X} {i : M.Hom N} {p : N.Hom P} (h : SES i p)
    (hm : M.FP) (hn : N.FP) (hp : P.FP) : mk hn = mk hm + mk hp :=
  KGroup.relation h _ ..

lemma mk_bij {M N : SheafM X} (hm : M.FP) (hn : N.FP) (f : M.Hom N)
    (hf : ∀ x, Function.Bijective (f x)) : mk hm = mk hn :=
  KGroup.mk_bij (q := ModSh.FP) (X.𝒪.vb_free _).fp hm hn f hf

lemma mk_equiv {M N : SheafM X} (hm : M.FP) (hn : N.FP) (e : M.Equiv N) :
    mk hm = mk hn :=
  mk_bij hm hn e.toHom fun x => (e x).bijective

def twist (L : X.Line) : G0 X →+ G0 X :=
  KGroup.lift (fun M h => mk ((show M.FP from h).twist L))
    (fun h _ _ _ => relation (h.twist L) ..)

@[simp] lemma twist_mk (L : X.Line) {M : SheafM X} (hm : M.FP) :
    twist L (mk hm) = mk (hm.twist L) :=
  KGroup.lift_mk ..

end G0

open Function

section

open IsBC TensorProduct in
/-- Variant of `IsBC.map_injective`, same square argument. -/
lemma injective_isBC
    {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
    {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]
    {M' : Type*} [AddCommGroup M'] [Module S M'] {N' : Type*} [AddCommGroup N'] [Module S N']
    {u : M → M'} {v : N → N'} (hu : IsBC σ u) (hv : IsBC σ v)
    (f : M →ₗ[R] N) (g : M' →ₗ[S] N') (sq : ∀ x, g (u x) = v (f x))
    (hinj : letI := σ.toAlgebra; Injective (f.lTensor S)) :
    Injective g := by
  let := σ.toAlgebra
  have e : g.comp ((tensor R S M).lift hu.linearMap) =
      ((tensor R S N).lift hv.linearMap).comp (f.baseChange S) := by
    apply (tensor R S M).ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mk_apply, LinearMap.baseChange_tmul]
    simp only [← mk_apply, lift_apply]
    exact sq x
  have bij := ((tensor R S M).iff_lift_bijective hu.linearMap).mp hu
  intro x y hxy
  obtain ⟨x, rfl⟩ := bij.2 x
  obtain ⟨y, rfl⟩ := bij.2 y
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, e] at hxy
  apply congrArg
  exact hinj ((((tensor R S N).iff_lift_bijective hv.linearMap).mp hv).1 hxy)

end

lemma pullvb (f : X ⟶ Y) {M : SheafM Y} (hm : M.VB) :
    (f.map𝒪.pullMod M).VB :=
  (f.map𝒪.isBC_unitMod M).vb hm

lemma pullfp (f : X ⟶ Y) {M : SheafM Y} (hm : M.FP) :
    (f.map𝒪.pullMod M).FP :=
  (f.map𝒪.isBC_unitMod M).fp hm

lemma pullrk (f : X ⟶ Y) {M : SheafM Y} {n} (hm : M.VBOfRank n) :
    (f.map𝒪.pullMod M).VBOfRank n :=
  fun _ => (f.map𝒪.isBC_unitMod M).isPullOn.freeAt Filter.univ_mem (hm _)

namespace SES

variable {M N P : SheafM Y} {i : M.Hom N} {p : N.Hom P}

lemma pull (h : SES i p) (f : X ⟶ Y) (hinj : ∀ x : X,
      letI := (f.map𝒪 x).toAlgebra; Injective ((i (f x)).lTensor (X.𝒪 x))) :
    SES (f.map𝒪.pullHom i) (f.map𝒪.pullHom p) where
  inj x := injective_isBC (f.map𝒪.isBC_unitMod M x) (f.map𝒪.isBC_unitMod N x)
    _ _ (f.map𝒪.pullHom_unitMod i x) (hinj x)
  exact x := IsBC.map_exact_or _ _ _ _ (f.map𝒪.isBC_unitMod M x) (f.map𝒪.isBC_unitMod N x)
    (f.map𝒪.isBC_unitMod P x) (f.map𝒪.pullHom_unitMod i x) (f.map𝒪.pullHom_unitMod p x)
    (h.exact _) (.inl (h.surj _))
  surj x := IsBC.map_surjective _ _ (f.map𝒪.isBC_unitMod P x)
    (f.map𝒪.pullHom_unitMod p x) (h.surj _)

lemma pullVB (h : SES i p) (hp : P.VB) (f : X ⟶ Y) :
    SES (f.map𝒪.pullHom i) (f.map𝒪.pullHom p) := by
  apply h.pull
  intro x
  let := (f.map𝒪 x).toAlgebra
  have := (hp (f x)).free
  exact LinearMap.lTensor_injective_of_exact_of_flat _ (h.surj (f x)) _ (h.inj _) (h.exact _) _

end SES

namespace K0

lemma mk_prod {M N : SheafM X} (hm : M.VB) (hn : N.VB) :
    mk (hm.prod hn) = mk hm + mk hn :=
  relation (SES.prod M N) hm (hm.prod hn) hn

def pull (f : X ⟶ Y) : K0 Y →+ K0 X :=
  KGroup.lift (fun _ h => mk (pullvb f h)) (fun h _ _ hp => relation (h.pullVB hp f) ..)

@[simp] lemma pull_mk (f : X ⟶ Y) {M : SheafM Y} (hm : M.VB) :
    pull f (mk hm) = mk (pullvb f hm) :=
  KGroup.lift_mk ..

lemma pull_bc (f : X ⟶ Y) {M : SheafM Y} {N : SheafM X} (hm : M.VB) (hn : N.VB)
    {u : ModSh.Map f.map𝒪 M N} (hu : u.IsBC) :
    pull f (mk hm) = mk hn := by
  rw [pull_mk]
  exact mk_bij _ _ u.fromPull (u.isBC_iff_bijective_fromPull.mp hu)

end K0

/-- Two sheaves are related by pullback. -/
@[expose] def SheafPull (f : X ⟶ Y) (M : SheafM Y) (N : SheafM X) : Prop :=
  ∃ u : ModSh.Map f.map𝒪 M N, u.IsBC

namespace SheafPull

lemma id (M : SheafM X) : SheafPull (𝟙 X) M M := by
  rw [SheafPull, Scheme.Hom.map𝒪_id]
  exact ⟨ModSh.Map.topId M, fun x => IsBC.id ..⟩

lemma comp {f : X ⟶ Y} {g : Y ⟶ Z} {M : SheafM Z} {N : SheafM Y} {P : SheafM X}
    (hf : SheafPull f N P) (hg : SheafPull g M N) :
    SheafPull (f ≫ g) M P := by
  rw [SheafPull, Scheme.Hom.map𝒪_comp]
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  exact ⟨u.topComp v, fun x => (hu x).comp (hv _)⟩

lemma pullMod (f : X ⟶ Y) (M : SheafM Y) : SheafPull f M (f.map𝒪.pullMod M) :=
  ⟨_, f.map𝒪.isBC_unitMod _⟩

lemma k {f : X ⟶ Y} {M : SheafM Y} {N : SheafM X} (h : SheafPull f M N)
    (hm : M.VB) (hn : N.VB) : K0.pull f (K0.mk hm) = K0.mk hn :=
  let ⟨_,hu⟩ := h
  K0.pull_bc f hm hn hu

end SheafPull

namespace K0

@[simp] lemma pull_id (x : K0 X) : pull (𝟙 X) x = x := by
  have h : pull (𝟙 X) = .id _ :=
    KGroup.hom_ext (fun M hm => (SheafPull.id M).k hm hm)
  rw [h]; rfl

lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : K0 Z) :
    pull (f ≫ g) x = pull f (pull g x) := by
  have h : pull (f ≫ g) = (pull f).comp (pull g) := by
    apply KGroup.hom_ext
    intro M hm
    change pull _ (mk hm) = pull f (pull g (mk hm))
    rw [pull_mk g, pull_mk f]
    exact ((SheafPull.pullMod f _).comp (SheafPull.pullMod g M)).k hm _
  rw [h]; rfl

lemma pull_twist (f : X ⟶ Y) (L : Y.Line) (x : K0 Y) :
    pull f (twist L x) = twist (f.lineMap L) (pull f x) := by
  have h : (pull f).comp (twist L) = (twist (f.lineMap L)).comp (pull f) := by
    apply KGroup.hom_ext
    intro M hm
    change pull f (twist L (mk hm)) = twist _ (pull f (mk hm))
    rw [twist_mk, pull_mk f hm, twist_mk]
    exact pull_bc _ _ _ ((f.map𝒪.isBC_unitMod M).twist L)
  exact DFunLike.congr_fun h x

/-- Class of a line bundle. -/
@[expose] def line (L : X.Line) : K0 X :=
  mk L.vb

@[simp] lemma pull_line (f : X ⟶ Y) (L : Y.Line) : pull f (line L) = line (f.lineMap L) :=
  pull_bc _ _ _ (f.map𝒪.isBC_mapLine L)

/-- The natural map K₀ → G₀. -/
def forget (X : Scheme.{0}) : K0 X →+ G0 X :=
  KGroup.inclusion fun M h => (show M.VB from h).fp

@[simp] lemma forget_mk {M : SheafM X} (hm : M.VB) :
    forget X (mk hm) = G0.mk hm.fp :=
  KGroup.inclusion_mk ..

lemma forget_twist (L : X.Line) (x : K0 X) :
    forget X (twist L x) = G0.twist L (forget X x) := by
  induction x using KGroup.induction with
  | mk M hm => simp
  | zero => simp
  | add _ _ hi hj => simp [hi, hj]
  | neg _ hi => simp [hi]

end K0

/-- K₀ → G₀ is an isomorphism. -/
@[expose] def KRegular (X : Scheme.{0}) : Prop := Function.Bijective (K0.forget X)

/-- Map from G₀ to K₀, when the forgetful map is bijective. -/
def G0.resolve (X : Scheme.{0}) : G0 X →+ K0 X := by
  classical
  exact if h : KRegular X then (AddEquiv.ofBijective (K0.forget X) h).symm else 0

lemma KRegular.forget_resolve (h : KRegular X) (x : G0 X) :
    K0.forget X (G0.resolve X x) = x := by
  rw [G0.resolve, dite_eq_left h]
  exact (AddEquiv.ofBijective (K0.forget X) h).apply_symm_apply _

lemma KRegular.resolve_forget (h : KRegular X) (x : K0 X) :
    G0.resolve X (K0.forget X x) = x :=
  h.1 (h.forget_resolve _)

lemma KRegular.resolve_vb (h : KRegular X) {M : SheafM X} (hm : M.VB) :
    G0.resolve X (G0.mk hm.fp) = K0.mk hm := by
  rw [← K0.forget_mk hm, h.resolve_forget]

lemma KRegular.resolve_twist (h : KRegular X) (L : X.Line) (x : G0 X) :
    G0.resolve X (G0.twist L x) = K0.twist L (G0.resolve X x) :=
  h.1 (by rw [K0.forget_twist, h.forget_resolve, h.forget_resolve])

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
