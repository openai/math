module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Germs
public import OAI.NumberTheory.Transcendence.MixedTate.DA.AffineLocal
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.YonedaOps
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Étale acyclicity via dual stalks

To test étale acyclicity of a cell complex, evaluate cell cohomology
into skyscraper complexes at geometric points, using germs
of smooth representables. We prove the detection criterion by
cochain probes mod boundaries.

This will be used to verify that the finite-presentation relations
(other than A¹) already hold after imposing étale descent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DA

open Cx

variable {k : Type} [Field k]

namespace Focus

variable (b : Focus k) (K : Cx.{0}) {Y Z : SmFT k}

@[implicit_reducible] def sky : (SmFT k)ᵒᵖ ⥤ Cx.{0} where
  obj Y := pi (fun _ : b.Germ Y.unop => K)
  map f := pi.lift (fun x => pi.π _ (b.map f.unop x))
  map_id _ := by ext; simp
  map_comp f g := by ext; simp [map_comp]

def skyπ (x : b.Germ Y) : (b.sky K).obj (op Y) ⟶ K :=
  pi.π _ x

lemma sky_ext {L : Cx} (f g : L ⟶ (b.sky K).obj (op Y))
    (h : ∀ x : b.Germ Y, f ≫ b.skyπ K x = g ≫ b.skyπ K x) : f = g := by
  ext i a
  apply pi.ext
  intro x
  exact congrArg (fun u : L ⟶ K => u.f i a) (h x)

lemma map_skyπ (f : Y ⟶ Z) (x : b.Germ Y) :
    (b.sky K).map f.op ≫ b.skyπ K x = b.skyπ K (b.map f x) := rfl

section Lift
variable (P : (SmFT k)ᵒᵖ ⥤ Cx.{0}) (a : ∀ i : b.I, P.obj (op (b.nb i)) ⟶ K)
  (ha : ∀ {i j} (h : i ≤ j), P.map (b.res h).op ≫ a j = a i)

def skyRead : b.Germ Y → (P.obj (op Y) ⟶ K) :=
  b.desc (fun i f => P.map f.op ≫ a i)
    (fun h f => by rw [op_comp, Functor.map_comp, Category.assoc, ha])

@[simp] lemma read_of {i : b.I} (f : b.nb i ⟶ Y) :
    b.skyRead K P a ha (b.of f) = P.map f.op ≫ a i := desc_of ..

def skyFamily (Y : SmFT k) : P.obj (op Y) ⟶ (b.sky K).obj (op Y) :=
  pi.lift (b.skyRead K P a ha)

lemma skyFamily_π (x : b.Germ Y) :
    b.skyFamily K P a ha Y ≫ b.skyπ K x = b.skyRead K P a ha x := rfl

def skyLift : P ⟶ b.sky K where
  app Y := b.skyFamily K P a ha Y.unop
  naturality := by
    rintro ⟨Z⟩ ⟨Y⟩ f
    let g : Y ⟶ Z := f.unop
    change P.map g.op ≫ _ = _ ≫ (b.sky K).map g.op
    apply b.sky_ext
    intro x
    obtain ⟨_,_,rfl⟩ := b.surj x
    simp [map_skyπ, skyFamily_π]

lemma skyLift_π {i : b.I} (f : b.nb i ⟶ Y) :
    (b.skyLift K P a ha).app (op Y) ≫ b.skyπ K (b.of f) = P.map f.op ≫ a i :=
  b.read_of K P a ha f

end Lift

end Focus

/-! ## Detection -/

namespace Detector

/-- Cochains modulo boundaries. -/
@[implicit_reducible] def quotient (n : ℤ) : Cx.{0} ⥤ AddCommGrpCat.{0} where
  obj P := .of (P.E n ⧸ P.boundaries n)
  map {X Y} f := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (f.f n) (fun _ h => Bdry.map h f))
  map_id _ := by ext; simp
  map_comp f g := by ext; rfl

def mkQ (n : ℤ) (X : Cx) : X.E n →+ (quotient n).obj X :=
  QuotientAddGroup.mk' _

lemma mkQ_zero {n : ℤ} {X : Cx} (x : X.E n) : mkQ n X x = 0 ↔ X.Bdry x :=
  QuotientAddGroup.eq_zero_iff x

lemma map_mkQ {n : ℤ} {X Y : Cx} (f : X ⟶ Y) (x : X.E n) :
    (quotient n).map f (mkQ n X x) = mkQ n Y (f.f n x) := rfl

variable (b : Focus k) (P : (SmFT k)ᵒᵖ ⥤ Cx.{0}) (n : ℤ)

abbrev diag := b.nbDiagram ⋙ P ⋙ quotient n
abbrev stalk := colimit (diag b P n)

open scoped TensorProduct

def ratMap (M : Type) [AddCommGroup M] : M →+ ℚ ⊗[ℤ] M :=
  (TensorProduct.mk ℤ ℚ M 1).toAddMonoidHom

lemma ratMap_zero (M : Type) [AddCommGroup M] (x : M) (h : ratMap M x = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x = 0 := by
  obtain ⟨c,hc⟩ := IsLocalizedModule.exists_of_eq
    (S := nonZeroDivisors ℤ) (f := TensorProduct.mk ℤ ℚ M 1)
    (x₁ := x) (x₂ := 0) (by rw [map_zero]; exact h)
  rw [smul_zero] at hc
  have hz : (c : ℤ) ≠ 0 := nonZeroDivisors.ne_zero c.prop
  refine ⟨(c : ℤ).natAbs, by omega, ?_⟩
  rw [← natCast_zsmul]
  change (c : ℤ) • x = 0 at hc
  rcases show ((c : ℤ).natAbs : ℤ) = c ∨ ((c : ℤ).natAbs : ℤ) = -(c : ℤ) by omega with h' | h'
  · rw [h', hc]
  · rw [h', neg_smul, hc, neg_zero]

abbrev vec := ℚ ⊗[ℤ] stalk b P n


def send (i : b.I) : P.obj (op (b.nb i)) ⟶ single n (vec b P n) :=
  single.lift ((ratMap _).comp ((colimit.ι (diag b P n) i).hom.comp (mkQ n _)))
    (fun x hx => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply]
      rw (transparency := .instances) [(mkQ_zero x).mpr hx, map_zero, map_zero])

lemma val_send (i : b.I) (x) :
    single.val ((send b P n i).f n x) =
      ratMap _ (colimit.ι (diag b P n) i (mkQ _ _ x)) := by
  simp [send]
  rfl

lemma comm {i j : b.I} (h : i ≤ j) :
    P.map (b.res h).op ≫ send b P n j = send b P n i := by
  apply single.lift_ext
  intro x
  simp only [comp_f, AddMonoidHom.coe_comp, Function.comp_apply, val_send]
  exact congrArg (ratMap _) (ConcreteCategory.congr_hom
    (colimit.w (diag b P n) (homOfLE h)) (mkQ n _ x))

lemma send_zero {i : b.I} (x : (P.obj (op (b.nb i))).E n)
    (h : single.val ((send b P n i).f n x) = 0) :
    ∃ (j : b.I) (e : i ≤ j) (m : ℕ), m ≠ 0 ∧
      (P.obj (op (b.nb j))).Bdry (m • (P.map (b.res e).op).f n x) := by
  rw [val_send] at h
  obtain ⟨m,hm,v⟩ := ratMap_zero _ _ h
  let D := diag b P n
  have z : colimit.ι D i (m • mkQ _ _ x) = colimit.ι D i 0 := by
    rw [map_nsmul, map_zero]
    exact v
  obtain ⟨j,t,_,w⟩ := (colimit_eq_iff _).mp z
  refine ⟨j,leOfHom t,m,hm,(mkQ_zero _).mp ?_⟩
  rw [map_zero, map_nsmul] at w
  rw [map_nsmul]
  exact w

lemma detect (x : (P.obj (op b.X)).H n)
    (h : ∀ (K : Cx) [K.Scalar ℚ] (a : P ⟶ b.sky K), (a.app _).H n x = 0) :
    ∃ (i : b.I) (m : ℕ), m ≠ 0 ∧ m • (P.map (b.base i).op).H n x = 0 := by
  obtain ⟨i⟩ := b.B.nonempty
  let K := single n (vec b P n)
  let a := b.skyLift K P _ (comm b P n)
  have z : (P.map (b.base i).op ≫ send b P n i).H n x = 0 := by
    rw [← b.skyLift_π K P _ (comm b P n), comp_H, AddMonoidHom.comp_apply, h K a, map_zero]
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  rw [Hom.H_cl _ hx] at z
  have v := congrArg (single.HEquiv n (vec b P n)) z
  rw [single.HEquiv_cl, map_zero] at v
  obtain ⟨j,t,m,hm,bdy⟩ := send_zero b P n ((P.map (b.base i).op).f n x) v
  refine ⟨j,m,hm,?_⟩
  rw [Hom.H_cl _ hx, ← natCast_zsmul, ← cl_zsmul (m : ℤ) (hx.map _),
    cl_eq_zero ((hx.map _).zsmul _), natCast_zsmul, ← b.res_base t, op_comp, Functor.map_comp]
  exact bdy

end Detector

lemma etale_of_sky (A : Cell (SmFT k))
    (h : ∀ (b : Focus k) (K : Cx) [K.Scalar ℚ], (A.coh (b.sky K)).Acyclic) :
    DAgm.IsEtaleZero A.yoneda := by
  intro X n x p
  let b : Focus k := ⟨X, OverPoint.ofPoint p⟩
  obtain ⟨i,m,hm,z⟩ := Detector.detect b A.yoneda n x (by
    intro K _ a
    have := h b K 0
    obtain ⟨H⟩ := (Cell.yonedaCl_zero_iff_homotopy a).mp (Subsingleton.elim ..)
    rw [(H.app _).H_eq]
    simp)
  exact ⟨_,b.base i,b.point i default,m,b.etale _,(b.base_point _).trans
    (OverPoint.center_ofPoint p),hm,z⟩

namespace Focus
variable (b : Focus k) (K : Cx.{0}) {X Y : SmFT k}

lemma sky_rat [K.Scalar ℚ] (X) : ((b.sky K).obj X).HasRatH := by
  change (pi (fun _ : b.Germ _ => K)).HasRatH
  exact hasRatH_of_module ℚ _

lemma sky_empty (X : SmFT k) (h : IsEmpty X.X) :
    ((b.sky K).obj (op X)).Acyclic := by
  intro n
  constructor
  intro x y
  exact pi.H_ext (fun t => ((b.empty h).false t).elim)

def skyH (X : SmFT k) (n : ℤ) :
    ((b.sky K).obj (op X)).H n ≃+ (b.Germ X → K.H n) :=
  pi.HEquiv _ _

lemma skyH_map (f : Y ⟶ X) (n y x) :
    b.skyH K Y n (((b.sky K).map f.op).H n y) x =
      b.skyH K X n y (b.map f x) :=
  pi.π_lift_H _ _ _

lemma sky_gal {p : Y ⟶ X} {I : Type} [Fintype I] {σ : I → (Y ⟶ Y)}
    (h : SmFT.Gal p σ) :
    Cell.GalExact (b.sky K) p σ := by
  have := h.etale
  have := h.surj
  choose s ps using b.map_surj p
  apply Cell.galExact_of_invariants _ _ _ h.perm
  · intro i u v e
    apply (b.skyH K X i).injective
    funext x
    rw [← ps x, ← b.skyH_map, ← b.skyH_map, e]
  · intro i y hy
    refine ⟨(b.skyH K X i).symm (fun x => b.skyH K Y i y (s x)), (b.skyH K Y i).injective ?_⟩
    funext u
    rw [b.skyH_map, AddEquiv.apply_symm_apply]
    obtain ⟨j,hj⟩ := b.gal h u (s (b.map p u)) (ps _).symm
    rw [← hj, ← b.skyH_map, hy]

lemma sky_nis {U V : SmFT k} {a : V ⟶ U} {d : V ⟶ Y} {i : U ⟶ X} {p : Y ⟶ X}
    (h : IsNisExcision i.base.hom p.base.hom)
    (w : IsPullback a.base.hom d.base.hom i.base.hom p.base.hom) :
    IsCart ((b.sky K).map i.op) ((b.sky K).map p.op)
      ((b.sky K).map a.op) ((b.sky K).map d.op) := by
  classical
  have := h.openImm
  have := w.mono_snd_of_mono
  let cut (n : ℤ) (x : b.Germ X → K.E n) : (b.Germ U → K.E n) × (b.Germ Y → K.E n) :=
    (fun u => x (b.map i u), fun y => x (b.map p y))
  let diff (n : ℤ) (z : (b.Germ U → K.E n) × (b.Germ Y → K.E n)) (v : b.Germ V) : K.E n :=
    z.1 (b.map a v) - z.2 (b.map d v)
  apply IsCart.of_shortExact
  constructor
  · intro n
    change Function.Injective (cut n)
    intro x y e
    funext t
    by_cases u : t ∈ Set.range (b.map i)
    · obtain ⟨s,rfl⟩ := u
      exact congrFun (congrArg Prod.fst e) s
    · obtain ⟨s,rfl,_⟩ := b.nis i p h t u
      exact congrFun (congrArg Prod.snd e) s
  · intro n
    change Function.Exact (cut n) (diff n)
    intro z
    constructor
    · intro e
      have fill (x : b.Germ X) :
          ∃ t, (∀ u, b.map i u = x → t = z.1 u) ∧ (∀ y, b.map p y = x → t = z.2 y) := by
        by_cases u : x ∈ Set.range (b.map i)
        · obtain ⟨s,rfl⟩ := u
          refine ⟨z.1 s, fun t ht => congrArg _ (b.map_mono _ ht).symm, ?_⟩
          intro y hy
          obtain ⟨v,rfl,rfl⟩ := b.pb w _ _ hy.symm
          exact sub_eq_zero.mp (congrFun e v)
        · obtain ⟨s,rfl,hs⟩ := b.nis i p h x u
          exact ⟨z.2 s,fun t ht => (u ⟨t,ht⟩).elim,fun y hy => congrArg _ (hs y hy).symm⟩
      choose l l₁ l₂ using fill
      exact ⟨l,Prod.ext (funext (fun t => l₁ _ t rfl)) (funext (fun t => l₂ _ t rfl))⟩
    · rintro ⟨x,rfl⟩
      funext v
      simp [cut, diff, ← map_comp, SmFT.pb_comm w]
  · intro n
    change Function.Surjective (diff n)
    intro z
    refine ⟨(0,Function.extend (b.map d) (fun v => -z v) 0),?_⟩
    funext v
    simp [diff,(b.map_mono d).extend_apply]

end Focus

/-! ## Finite relations without A¹ -/

end OAI.NumberTheory.Transcendence.DA

namespace OAI.NumberTheory.Transcendence.DA

open Cell

variable {k : Type} [Field k]

/-- Subset of the test relations: omit the line. -/
inductive EtRel : Cell (SmFT k) → Prop
  | rat (A) (n : ℕ) (hn : n ≠ 0) : EtRel (cone (n • 𝟙 A))
  | empty (X : SmFT k) (h : IsEmpty X.X) : EtRel (single X)
  | nis {X Y U V : SmFT k} {a : V ⟶ U} {b : V ⟶ Y} {i : U ⟶ X} {p : Y ⟶ X}
      (e : IsNisExcision i.base.hom p.base.hom)
      (h : IsPullback a.base.hom b.base.hom i.base.hom p.base.hom) :
      EtRel (cone (pairMap b i a p (SmFT.pb_comm h)))
  | gal {X Y : SmFT k} {p : Y ⟶ X} {I : Type} [Fintype I] [Nonempty I]
      {σ : I → (Y ⟶ Y)} (h : SmFT.Gal p σ) :
      EtRel (cone (galMap p σ h.over))

variable {A : Cell (SmFT k)}

lemma EtRel.test (h : EtRel A) : DAgm.Test A := by
  cases h with
  | rat _ _ n => exact .rat _ _ n
  | empty _ e => exact .empty _ e
  | nis e w => exact .nis e w
  | gal g => exact .gal g

lemma test_cases (h : DAgm.Test A) :
    EtRel A ∨ ∃ X, A = pair (SmFT.fst X (SmFT.line k)) := by
  cases h with
  | rat _ _ n => exact .inl (.rat _ _ n)
  | empty _ e => exact .inl (.empty _ e)
  | nis e w => exact .inl (.nis e w)
  | gal g => exact .inl (.gal g)
  | line X => exact .inr ⟨X,rfl⟩

/-- Relations in the étale part of the finite presentation are
rationally locally acyclic. -/
lemma etale_zero (h : Thick EtRel A) : DAgm.IsEtaleZero A.yoneda := by
  refine etale_of_sky A (fun b K _ => h.acyclic _ ?_)
  intro X r
  cases r with
  | rat _ _ n => exact acyclic_cone_nsmul_id _ _ (fun _ => b.sky_rat K _) _ n
  | empty _ e => exact (acyclic_single_iff ..).mpr (b.sky_empty _ _ e)
  | nis e w =>
    rw [← qiso_pull_iff, qiso_pull_pairMap_iff]
    exact b.sky_nis K e w
  | gal g =>
    rw [← qiso_pull_iff]
    exact qiso_pull_galMap _ _ _ _ (b.sky_rat K _) (b.sky_rat K _) (b.sky_gal K g)

end OAI.NumberTheory.Transcendence.DA
