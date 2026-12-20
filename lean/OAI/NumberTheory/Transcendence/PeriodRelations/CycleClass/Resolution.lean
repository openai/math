module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.PrimeCycle
public import OAI.NumberTheory.Transcendence.Geo.QC.Free

import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.Deep.Frob.LocalizedStalk

/-!
# Resolution theorem on K₀ & base change

Filter coherent modules by projective dimension; use vector bundle resolutions one step
at a time (Quillen's argument in degree zero). This file proves `KRegular` and
`Resolves.induction` for smooth quasi-projective schemes over fields and DVRs.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open Function

variable {X : Scheme.{0}}
variable {M N P : SheafM X}

public lemma SES.ker {p : M.Hom N} (hp : ∀ x, Surjective (p x)) :
    SES p.ker.subtype p where
  inj x := p.ker.subtype_injective x
  exact _ y := ⟨fun h => ⟨⟨y,h⟩,rfl⟩, by rintro ⟨z,rfl⟩; exact z.2⟩
  surj := hp

public lemma SES.zero {i : M.Hom N} {p : N.Hom P} (h : SES i p) (x : X) (m : M x) :
    p x (i x m) = 0 :=
  (h.exact x _).mpr ⟨_,rfl⟩

public lemma SES.prod' (M N : SheafM X) : SES (M.inr N) (M.fst N) where
  inj _ _ _ h := congrArg Prod.snd h
  exact _ z := ⟨fun h => ⟨z.2, Prod.ext h.symm rfl⟩, by rintro ⟨_,rfl⟩; rfl⟩
  surj _ y := ⟨⟨y,0⟩,rfl⟩

namespace Quillen

variable {A B C : SheafM X} {i : M.Hom N} {p : N.Hom P}

private lemma snake (h : SES i p)
    (a : M.Hom A) (b : N.Hom B) (j : A.Hom B)
    (u : b.ker.mod.Hom C) (v : C.Hom P)
    (ha : ∀ x, Surjective (a x)) (hj : ∀ x, Function.Injective (j x))
    (hv : ∀ x, Function.Injective (v x))
    (sq : ∀ x m, b x (i x m) = j x (a x m))
    (vu : ∀ x y, v x (u x y) = p x y.1)
    (gen : ∀ x z y, p x y = v x z → b x y ∈ Set.range (j x)) :
    ∃ f : a.ker.mod.Hom b.ker.mod, SES f u := by
  have e (x) (m) : i x m ∈ b.ker x ↔ m ∈ a.ker x := by
    change b x (i x m) = 0 ↔ a x m = 0
    rw [sq, map_eq_zero_iff _ (hj x)]
  refine ⟨i.restrict (fun x m => (e x m).mpr), ?_, ?_, ?_⟩
  · intro x y z hyz
    exact Subtype.ext (h.inj x (congrArg Subtype.val hyz))
  · intro x y
    rw [← map_eq_zero_iff _ (hv x), vu, h.exact x]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨⟨m,(e x m).mp (hm.symm ▸ y.2)⟩, Subtype.ext hm⟩
    · rintro ⟨m,rfl⟩
      exact ⟨m.1,rfl⟩
  · intro x z
    obtain ⟨y,hy⟩ := h.surj x (v x z)
    obtain ⟨t,ht⟩ := gen x z y hy
    obtain ⟨m,rfl⟩ := ha x t
    have hy' : b x (y - i x m) = 0 := by rw [map_sub, sq, ht, sub_self]
    refine ⟨⟨_,hy'⟩, hv x ?_⟩
    rw [vu]
    change p x (y - i x m) = v x z
    rw [map_sub, h.zero, sub_zero, hy]

end Quillen

public lemma free_cover [CompactSpace X] (hm : M.FT) (hg : M.Generated) :
    ∃ (n : ℕ) (p : (X.𝒪.free (Fin n)).Hom M), ∀ x, Surjective (p x) := by
  obtain ⟨n,p,hp,h⟩ := ModSh.GeneratedOn.finite_genOn hg isCompact_univ (fun x _ => hm x)
  exact ⟨n,hp.hom,fun x => h x trivial⟩

namespace Quillen

@[expose] public def Covers (X : Scheme.{0}) : Prop :=
  ∀ M : SheafM X, M.FP →
    ∃ (V : SheafM X) (p : V.Hom M), V.VB ∧ ∀ x, Surjective (p x)

public lemma covers_qp {S : Scheme.{0}} [IsAffine S] (f : X ⟶ S) [IsQuasiProjective f] :
    Covers X := by
  intro M hm
  obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple f
  have := hL.compactSpace
  obtain ⟨r,hr⟩ := (hL.eventually_generated hm.qc hm.ft).exists
  obtain ⟨n,p,hp⟩ := free_cover (hm.ft.twist _) hr
  let U := (L ^ r)⁻¹
  have e : M = (M.twist (L ^ r)).twist U := by
    rw [ModSh.twist_twist, inv_mul_cancel, ModSh.twist_one]
  rw [e]
  exact ⟨_,p.twist U,(X.𝒪.vb_free _).twist U,hp⟩

structure stage (n : ℕ) (M : SheafM X) : Prop where
  fp : M.FP
  pd (x : X) : Module.PdLE (X.𝒪 x) (M x) n

variable {n : ℕ}

lemma step (X : Scheme.{0}) (n : ℕ) : stage (X := X) n ≤ stage (n+1) :=
  fun _ h => ⟨h.fp, fun x => (h.pd x).mono (Nat.le_succ _)⟩

lemma vb (h : M.VB) : stage n M :=
  ⟨h.fp, fun x => by
    have := (h x).free
    exact (Module.pdLE_zero.mpr (by infer_instance)).mono (Nat.zero_le _)⟩

lemma bottom (X : Scheme.{0}) : ModSh.VB = stage (X := X) 0 := by
  refine le_antisymm (fun _ => vb) fun M h x => ?_
  have : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.Os x))
  have := (h.fp.ft x).finite
  exact (h.fp x).vbAt_of_free (Module.pdLE_zero_iff_free.mp (h.pd x))

variable {V W : SheafM X}

structure Cover {V M : SheafM X} (a : V.Hom M) : Prop where
  src : V.VB
  surj (x : X) : Surjective (a x)

lemma Covers.exists_cover (h : Covers X) (hm : M.FP) :
    ∃ (V : SheafM X) (a : V.Hom M), Cover a :=
  let ⟨V,a,v,s⟩ := h M hm
  ⟨V,a,v,s⟩

variable {a : V.Hom M}

lemma Cover.coprod (ha : Cover a) (b : W.Hom M) (hw : W.VB) :
    Cover (b.coprod a) where
  src := hw.prod ha.src
  surj x y := by
    obtain ⟨m,rfl⟩ := ha.surj x y
    exact ⟨⟨0,m⟩, show b x 0 + a x m = a x m by rw [map_zero, zero_add]⟩

section Step

open KGroup

variable [IsLocallyNoetherian X] (hm : stage (n+1) M)

include hm in
lemma Cover.ker (ha : Cover a) : stage n a.ker.mod where
  fp := ha.src.fp.ker a hm.fp.qc
  pd x := by
    have := (ha.src x).free
    exact (Module.pdLE_ker _ (ha.surj x) _).mp (hm.pd x)

def val (ha : Cover a) : KGroup (stage (X := X) n) :=
  mk _ (vb ha.src) - mk _ (ha.ker hm)

lemma val_extend {b : W.Hom M} (ha : Cover a) (hb : Cover b)
    {i : V.Hom W} {p : W.Hom P} (h : SES i p) (hp : P.VB) (sq : b.comp i = a) :
    val hm ha = val hm hb := by
  subst a
  obtain ⟨_,e⟩ := snake h _ b (.id _) (p.comp b.ker.subtype) (.id _) ha.surj
    (fun _ => injective_id) (fun _ => injective_id) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => ⟨_,rfl⟩)
  rw [val, val, relation h _ (vb ha.src) (vb hb.src) (vb hp),
    relation e _ (ha.ker hm) (hb.ker hm) (vb hp), add_sub_add_right_eq_sub]

lemma val_unique {b : W.Hom M} (ha : Cover a) (hb : Cover b) :
    val hm ha = val hm hb := by
  have h := hb.coprod a ha.src
  exact (val_extend hm ha h (SES.prod _ _) hb.src (a.coprod_inl b)).trans
    (val_extend hm hb h (SES.prod' _ _) ha.src (a.coprod_inr b)).symm

variable (c : Covers X)

lemma exists_euler (c : Covers X) (hm : stage (n+1) M) :
    ∃ x, ∀ (V : SheafM X) (a : V.Hom M) (ha : Cover a), x = val hm ha := by
  obtain ⟨_,_,ha⟩ := c.exists_cover hm.fp
  exact ⟨_, fun _ _ hb => val_unique hm ha hb⟩

def euler (c : Covers X) (hm : stage (n+1) M) :=
  (exists_euler c hm).choose

lemma euler_eq (ha : Cover a) :
    euler c hm = mk _ (vb ha.src) - mk _ (ha.ker hm) :=
  (exists_euler c hm).choose_spec _ _ ha

lemma euler_add {i : M.Hom N} {p : N.Hom P} (h : SES i p)
    (hn : stage (n+1) N) (hp : stage (n+1) P) :
    euler c hn = euler c hm + euler c hp := by
  obtain ⟨V,a,ha⟩ := c.exists_cover hm.fp
  obtain ⟨W,b,hb⟩ := c.exists_cover hn.fp
  let e := (i.comp a).coprod b
  have he : Cover e := hb.coprod _ ha.src
  have hd : Cover (p.comp b) := ⟨hb.src,fun x => (h.surj x).comp (hb.surj x)⟩
  have sq (x) (y) : p x (e x y) = (p.comp b) x y.2 := by
    change p x (i x (a x y.1) + b x y.2) = p x (b x y.2)
    rw [map_add, h.zero, zero_add]
  let u : e.ker.mod.Hom (p.comp b).ker.mod :=
    (V.snd W).restrict (by
      intro x y (hy : e x y = 0)
      change (p.comp b) x y.2 = 0
      rw [← sq, hy, map_zero])
  obtain ⟨_,ex⟩ := snake (SES.prod V W) a e i u _ ha.surj h.inj
    (p.comp b).ker.subtype_injective
    (fun x m => by
      change i x (a x m) + b x 0 = i x (a x m)
      rw [map_zero, add_zero])
    (fun _ _ => rfl)
    (fun x z y (hy : y.2 = z.1) => (h.exact x _).mp (by rw [sq, hy]; exact z.2))
  rw [euler_eq _ _ he, euler_eq _ _ ha, euler_eq _ _ hd,
    relation (SES.prod V W) _ (vb ha.src) (vb he.src) (vb hd.src),
    relation ex _ (ha.ker hm) (he.ker hn) (hd.ker hp), add_sub_add_comm]

include c in
lemma bijective_step (n : ℕ) : Bijective (inclusion (step X n)) := by
  constructor
  · let f : KGroup (stage (X := X) (n+1)) →+ KGroup (stage (X := X) n) :=
      lift (fun _ => euler c) (fun h hm => euler_add hm c h)
    have e : f.comp (inclusion (step X n)) = .id _ := by
      apply hom_ext
      intro M hm
      obtain ⟨_,_,ha⟩ := c.exists_cover hm.fp
      change f _ = mk _ hm
      unfold f
      rw [inclusion_mk, lift_mk, euler_eq _ _ ha, sub_eq_iff_eq_add']
      exact relation (SES.ker ha.surj) ..
    exact LeftInverse.injective (g := f) (fun x => DFunLike.congr_fun e x)
  · intro x
    change x ∈ (inclusion (step X n)).range
    induction x using KGroup.induction with
    | zero => exact zero_mem _
    | add _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
    | neg _ ih => exact neg_mem ih
    | mk M hm =>
      obtain ⟨_,_,ha⟩ := c.exists_cover hm.fp
      refine ⟨mk _ (vb ha.src) - mk _ (ha.ker hm), ?_⟩
      rw [map_sub, inclusion_mk, inclusion_mk, sub_eq_iff_eq_add']
      exact relation (SES.ker ha.surj) ..

end Step

open KGroup

lemma incl_refl (r : SheafM X → Prop) :
    Bijective (inclusion (le_refl r)) := by
  have e : inclusion (le_refl r) = .id _ := hom_ext fun _ _ => inclusion_mk ..
  rw [e]
  exact bijective_id

def Iso (r s : SheafM X → Prop) : Prop :=
  ∃ h : r ≤ s, Bijective (inclusion h)

lemma Iso.trans {r s t : SheafM X → Prop} (a : Iso r s) (b : Iso s t) : Iso r t := by
  obtain ⟨h,ha⟩ := a
  obtain ⟨k,hb⟩ := b
  have e : inclusion (h.trans k) = (inclusion k).comp (inclusion h) :=
    hom_ext fun _ _ => by rw [AddMonoidHom.comp_apply, inclusion_mk, inclusion_mk, inclusion_mk]
  exact ⟨h.trans k, by rw [e]; exact hb.comp ha⟩

lemma bijective [IsLocallyNoetherian X] (c : Covers X) (n : ℕ) :
    Iso ModSh.VB (stage (X := X) n) := by
  induction n with
  | zero =>
    rw [bottom]
    exact ⟨_,incl_refl _⟩
  | succ n ih =>
    exact ih.trans ⟨_,bijective_step c n⟩

end Quillen

public structure Resolves (X : Scheme.{0}) : Prop where
  regular : KRegular X
  induction (C : ∀ M : SheafM X, M.FP → Prop)
    (vb : ∀ {M} (h : M.VB), C M h.fp)
    (step : ∀ {M V N} {i : M.Hom V} {p : V.Hom N}, SES i p → V.VB →
      ∀ {hm hn}, C M hm → C N hn)
    (M) (hm) : C M hm

open Quillen

section
variable [IsLocallyNoetherian X]

lemma resolves_top (c : Covers X) (n : ℕ) (h : ModSh.FP = stage (X := X) n) :
    Resolves X where
  regular := by
    have e : Quillen.Iso (X := X) ModSh.VB ModSh.FP := by rw [h]; exact bijective c n
    have e' : K0.forget X = KGroup.inclusion e.choose :=
      KGroup.hom_ext fun _ hm => (K0.forget_mk hm).trans (KGroup.inclusion_mk ..).symm
    rw [KRegular, e']
    exact e.choose_spec
  induction C vb step M hm := by
    suffices ∀ r M (h : stage r M), C M h.fp from this n M (by rw [← h]; exact hm)
    clear h M hm
    intro r
    induction r with
    | zero =>
      intro M hm
      exact vb (by rw [bottom]; exact hm)
    | succ r ih =>
      intro M hm
      obtain ⟨_,_,ha⟩ := c.exists_cover hm.fp
      exact step (SES.ker ha.surj) ha.src (ih _ (ha.ker hm))

open IsLocalRing in
omit [IsLocallyNoetherian X] in
/-- Resolution theorem. -/
public theorem resolves {R : Type} [CommRing R] [IsLocalRing R] [IsRegularRing R]
    (f : X ⟶ Sp R) [Smooth f] [IsQuasiProjective f] : Resolves X := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨_,hL⟩ := IsQuasiProjective.exists_isAmple f
  have := hL.compactSpace
  obtain ⟨n,hn⟩ := (isCompact_range f.isLocallyConstant_rdim.continuous).finite_of_discrete.bddAbove
  let z : Sp R := closedPoint R
  have reg (y : Sp R) : IsRegularLocalRing ((Sp R).Os y) :=
    IsRegularLocalRing.of_ringEquiv (Sp.osEquiv y).symm
  apply resolves_top (covers_qp f) (embeddingDim ((Sp R).Os z) + n)
  refine le_antisymm (fun M hm => ⟨hm, fun x => ?_⟩) (fun _ h => h.fp)
  have := (f.smoothAt x).regular
  have h : Order.coheight x ≤ Order.coheight z + n := calc
    _ ≤ Order.coheight (f x) + f.rdim x := by
      rw [(f.smoothAt x).relative_dimension]
      exact le_self_add
    _ ≤ _ := add_le_add
      (Order.coheight_anti (Scheme.le_iff_specializes.mpr (specializes_closedPoint (f x))))
      (by exact_mod_cast (hn (Set.mem_range_self x)))
  rw [Scheme.coheight_of_regular, Scheme.coheight_of_regular] at h
  have : Module.Finite (X.Os x) (M x) := (hm.ft x).finite
  change Module.PdLE (X.Os x) (M x) _
  exact Module.pdLE_of_regularLocal.mono (by exact_mod_cast h)

end

/-! ## Base change of K-classes -/

variable {Y : Scheme.{0}}

open TensorProduct

lemma ideal_bc {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
    (I : Ideal R) (J : Ideal S) (e : J = I.map σ)
    (w : (R ⧸ I) → (S ⧸ J))
    (hw : ∀ x, w (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (σ x)) :
    IsBC σ w := by
  subst J
  constructor
  rintro _ rfl
  refine ⟨(Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.toLinearEquiv, ?_⟩
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hw]
  simp [Algebra.smul_def]

public lemma SheafPull.closed (f : X ⟶ Y) (I : Y.IdealSheafData) :
    SheafPull f (closedMod I) (closedMod (I.comap f)) := by
  have hle (x) : I.stalk (f x) ≤ Ideal.comap (f.mapOs x) ((I.comap f).stalk x) := by
    rw [I.stalk_comap]
    exact Ideal.le_comap_map
  let u : ModSh.Map f.map𝒪 (closedMod I) (closedMod (I.comap f)) := {
    stalk x := Submodule.mapQ _ _ (f.map𝒪 x).toSemilinearMap (hle x)
    good := ((TopSite.map f.cts).pull_map (idealSub I).mkQ.good).of_surjective
      (fun _ => (idealSub I).mkQ_surjective _) (fun _ _ hs =>
        (idealSub (I.comap f)).mkQ.good (f.map𝒪.good hs))
  }
  exact ⟨u, fun x => ideal_bc _ _ (I.stalk_comap f x) _ (fun _ => rfl)⟩

variable {T S : Scheme.{0}}

section

variable (hy : Resolves Y) (hx : KRegular X) (f : X ⟶ Y)

/-- Sufficient condition (e.g. Tor vanishing) on a module to get K-class compatibility:
exactness on pulling a vector-bundle cover of such a module, with the condition inherited
by the syzygy. -/
@[expose] public def PullTest (r : SheafM Y → Prop) : Prop :=
  ∀ ⦃M V N : SheafM Y⦄ ⦃i : M.Hom V⦄ ⦃p : V.Hom N⦄, SES i p → V.VB → r N →
    r M ∧ SES (f.map𝒪.pullHom i) (f.map𝒪.pullHom p)

include hy hx

lemma PullTest.pull {r} (h : PullTest f r) (N : SheafM Y) (hn : N.FP) :
    r N → K0.pull f (G0.resolve Y (G0.mk hn)) =
      G0.resolve X (G0.mk (pullfp f hn)) := by
  refine hy.induction (fun N hn => r N → K0.pull f (G0.resolve Y (G0.mk hn)) =
    G0.resolve X (G0.mk (pullfp f hn))) ?_ ?_ N hn
  · intro V hv _
    rw [hy.regular.resolve_vb hv, K0.pull_mk]
    exact (hx.resolve_vb (pullvb f hv)).symm
  · intro M V N i p e hv hm hn ih hN
    obtain ⟨hM,e'⟩ := h e hv hN
    apply add_left_cancel (a := K0.pull f (G0.resolve Y (G0.mk hm)))
    rw [← map_add, ← map_add, ← G0.relation e hm hv.fp hn, hy.regular.resolve_vb hv,
      K0.pull_mk, ih hM, ← map_add, ← G0.relation e' _ (pullvb f hv).fp,
      hx.resolve_vb]

public lemma PullTest.pull_closed [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {r} (h : PullTest f r) (I : Y.IdealSheafData) (hI : r (closedMod I)) :
    K0.pull f (K0.closed I) = K0.closed (I.comap f) := by
  obtain ⟨u,hu⟩ := SheafPull.closed f I
  refine (h.pull hy hx f _ (closedMod_fp _) hI).trans (congrArg _ ?_)
  exact G0.mk_bij _ _ u.fromPull (u.isBC_iff_bijective_fromPull.mp hu)

end

namespace CartFlat

open TensorProduct.AlgebraTensorModule

section Algebra

variable {R A C : Type} [CommRing R] [CommRing A] [CommRing C]

variable {B : Type} [CommRing B]
variable {L D E : Type} [AddCommGroup L] [AddCommGroup D] [AddCommGroup E]
variable [Module A L] [Module A D] [Module A E]

-- Relative purity for R-algebras.
lemma inj_reassoc [Algebra R A] [Algebra R B]
    [Module R L] [Module R D] [IsScalarTower R A L] [IsScalarTower R A D]
    (i : L →ₗ[A] D)
    (hi : Function.Injective ((i.restrictScalars R).lTensor B)) :
    Function.Injective (i.lTensor (A ⊗[R] B)) := by
  rw [LinearMap.lTensor_inj_iff_rTensor_inj] at hi ⊢
  have sq (x : L ⊗[R] B) :
      (cancelBaseChange R A A D B).symm ((i.restrictScalars R).rTensor B x) =
      i.rTensor _ ((cancelBaseChange R A A L B).symm x) := by
    induction x with
    | tmul => simp
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  intro x y h
  obtain ⟨x,rfl⟩ := (cancelBaseChange R A A L B).symm.surjective x
  obtain ⟨y,rfl⟩ := (cancelBaseChange R A A L B).symm.surjective y
  rw [← sq, ← sq] at h
  exact congrArg _ (hi ((cancelBaseChange R A A D B).symm.injective h))

lemma inj_trans [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.Flat B C] (i : L →ₗ[A] D) (hi : Function.Injective (i.baseChange B)) :
    Function.Injective (i.baseChange C) := by
  have hh : Function.Injective ((i.baseChange B).baseChange C) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hi
  rw [LinearMap.baseChange_baseChange] at hh
  intro x y h
  obtain ⟨x,rfl⟩ := (cancelBaseChange A B C C L).surjective x
  obtain ⟨y,rfl⟩ := (cancelBaseChange A B C C L).surjective y
  exact congrArg _ (hh (congrArg (cancelBaseChange A B C C D).symm h))

def Over (f : R →+* A) (L : Type) [AddCommGroup L] [Module A L] : Prop :=
  letI := Module.compHom L f
  Module.Flat R L

lemma tower (f : R →+* A) (L : Type) [AddCommGroup L] [Module A L] :
    letI := Module.compHom L f
    letI := f.toAlgebra
    IsScalarTower R A L := by
  let := f.toAlgebra
  let := Module.compHom L f
  exact ⟨fun r a x => mul_smul (f r) a x⟩

lemma step {f : R →+* A} (hf : f.Flat) [Module.Free A D]
    (i : L →ₗ[A] D) (p : D →ₗ[A] E)
    (hi : Function.Injective i) (hp : Surjective p) (h : Function.Exact i p)
    (he : Over f E) :
    Over f L ∧ ∀ {B C : Type} [CommRing B] [CommRing C]
      {g : R →+* B} {s : A →+* C} {t : B →+* C}, RingHom.LocalizedPushout f g s t →
        letI := s.toAlgebra
        Function.Injective (i.lTensor C) := by
  let := f.toAlgebra
  let := Module.compHom L f
  let := Module.compHom D f
  let := Module.compHom E f
  have : IsScalarTower R A L := tower f L
  have : IsScalarTower R A D := tower f D
  have : IsScalarTower R A E := tower f E
  have : Module.Flat R A := hf
  have : Module.Flat R E := he
  have : Module.Flat R D := Module.Flat.trans R A D
  refine ⟨Cx.Res.flat_left_of_exact (i.restrictScalars R) (p.restrictScalars R) hi hp h, ?_⟩
  intro B C _ _ g s t sq
  let := s.toAlgebra
  let := g.toAlgebra
  let := (RingHom.tensorDesc (R := R) s t sq.comm).toAlgebra
  obtain ⟨P,_⟩ := sq.localization
  have := IsLocalization.flat C P
  have : IsScalarTower A (A ⊗[R] B) C := .of_algebraMap_eq'
    (RingHom.tensorDesc_inl (R := R) sq.comm).symm
  exact inj_trans (B := A ⊗[R] B) (C := C) i
    (inj_reassoc (B := B) i
      (LinearMap.lTensor_injective_of_exact_of_flat (p.restrictScalars R) hp
        (i.restrictScalars R) hi h B))

lemma over_quot (f : R →+* A) (s : A →+* C) (I : Ideal A)
    (hs : Surjective s) (he : RingHom.ker s = I) (hc : (s.comp f).Flat) :
    Over f (A ⧸ I) := by
  subst I
  let := s.toAlgebra
  let := (s.comp f).toAlgebra
  let := Module.compHom (A ⧸ RingHom.ker s) f
  have : Module.Flat R C := hc
  exact Module.Flat.of_linearEquiv {
    __ := RingHom.quotientKerEquivOfSurjective hs
    map_smul' := by
      intro r x
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact s.map_mul (f r) a
  }

lemma over_subsingleton (f : R →+* A) (L : Type) [AddCommGroup L] [Module A L]
    [Subsingleton L] : Over f L := by
  let := Module.compHom L f
  exact inferInstanceAs (Module.Flat R L)

end Algebra

variable {f : X ⟶ Y} {b : Y ⟶ S}

def r (b : Y ⟶ S) (N : SheafM Y) : Prop := ∀ y, Over (b.map𝒪 y) (N y)

lemma closed (I : Y.IdealSheafData) (hI : Flat (I.subschemeι ≫ b)) : r b (closedMod I) := by
  intro y
  change Over (b.mapOs y) (Y.Os y ⧸ I.stalk y)
  by_cases he : I.stalk y = ⊤
  · rw [he]
    exact over_subsingleton _ _
  · obtain ⟨z,rfl⟩ := I.range_subschemeι.ge (I.mem_support_iff_stalk_ne_top.mpr he)
    refine over_quot _ (I.subschemeι.mapOs z) _ (I.subschemeι.stalkMap_surjective z)
      (I.ker_mapOs_subschemeι z) ?_
    rw [← Scheme.Hom.comp_mapOs]
    exact Flat.stalkMap (I.subschemeι ≫ b) z

lemma cart {a : X ⟶ T} {g : T ⟶ S} (sq : IsPullback f a b g) (hb : Flat b) :
    PullTest f (r b) := by
  intro M V N i p e hv hn
  have := fun y => (hv y).free
  have h := fun y => step (f := b.map𝒪 y) (Flat.stalkMap b y) _ _
    (e.inj y) (e.surj y) (e.exact y) (hn y)
  exact ⟨fun y => (h y).1, e.pull f (fun x => (h _).2 (sq.localizedPushout_mapOs x))⟩

lemma flat (hf : Flat f) : PullTest f (fun _ => True) := by
  intro M V N i p e _ _
  refine ⟨trivial,e.pull f (fun x => ?_)⟩
  let := (f.map𝒪 x).toAlgebra
  have : Module.Flat (Y.𝒪 (f x)) (X.𝒪 x) := Flat.stalkMap f x
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (e.inj _)

end CartFlat

public lemma Resolves.primeLaw [IsLocallyNoetherian Y] (hy : Resolves Y) :
    PrimeLaw Y where
  regular := hy.regular
  pull_flat hx f hf I := (CartFlat.flat hf).pull_closed hy hx f I trivial
  pull_cart hx _ _ _ _ sq hb I hI :=
    (CartFlat.cart sq hb).pull_closed hy hx _ I (CartFlat.closed I hI)

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
