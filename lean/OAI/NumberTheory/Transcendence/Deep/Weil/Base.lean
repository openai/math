module

public import OAI.NumberTheory.Transcendence.Geo.Point.Section
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
public import Mathlib.RingTheory.AdicCompletion.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Base settings for the Weil argument

`Setting` fixes the parameters of the proof: p, the residue field k,
and a complete local ring O mapping onto k.

Use schemes X in `SchFT S.O`, and write `special X` for the special fiber.
We work both with ordinary arrows and special arrows. We mostly work with
`Pts X` (k-points) directly, with `act` for the action of special arrows.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil

structure Setting where
  p : ℕ
  [prime : Fact p.Prime]
  k : Type
  [field : Field k]
  [closed : IsAlgClosed k]
  [char : CharP k p]
  [algebra : Algebra (ZMod p) k]
  [alg : Algebra.IsAlgebraic (ZMod p) k]
  two : (2 : k) ≠ 0
  O : Type
  [ring : CommRing O]
  [loc : IsLocalRing O]
  [noeth : IsNoetherianRing O]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  σ : O →+* k
  surj : Function.Surjective σ

attribute [instance] Setting.prime Setting.field Setting.closed Setting.char Setting.algebra Setting.alg
attribute [instance] Setting.ring Setting.loc Setting.noeth Setting.complete

variable {S : Setting} {X Y Z : SchFT S.O}

abbrev Pts (X : SchFT S.O) := X.pt (Sp.pt S.σ)

def special (X : SchFT S.O) : SchFT S.k := X.baseChange (Sp.map S.σ)

def specCart (X : SchFT S.O) : SFT.Cart (Sp.map S.σ) (special X) X :=
  X.cart (Sp.map S.σ)

abbrev Setting.bot (S : Setting) : SchFT S.O := SFT.base (Sp S.O)

abbrev Setting.space (S : Setting) (ι : Type) [Finite ι] : SchFT S.O :=
  PSpace.rel ι (Sp S.O)

abbrev Setting.P (S : Setting) (n : ℕ) : SchFT S.O := S.space (Fin (n+1))

abbrev SpecEnd (X : SchFT S.O) := CategoryTheory.End (special X)

def red (f : X ⟶ Y) : special X ⟶ special Y := f.baseChange (Sp.map S.σ)

@[simp] lemma red_id (X : SchFT S.O) : red (𝟙 X) = 𝟙 _ := SFT.baseChange_id

lemma red_comp (f : X ⟶ Y) (g : Y ⟶ Z) : red (f ≫ g) = red f ≫ red g :=
  SFT.baseChange_comp f g _

lemma red_comm (f : X ⟶ Y) : (specCart X).Comm (specCart Y) (red f) f :=
  SFT.comm_baseChange f _

instance (f : X ⟶ Y) [IsClosedImmersion f.hom] : IsClosedImmersion (red f).hom :=
  MorphismProperty.of_isPullback (red_comm f).pb inferInstance

def specPts (X : SchFT S.O) : (special X).ratPt ≃ Pts X :=
  (specCart X).ratEquiv

def act (f : special X ⟶ special Y) (x : Pts X) : Pts Y :=
  specPts Y (f.pt ((specPts X).symm x))

lemma act_def (f : special X ⟶ special Y) (x : Pts X) :
    act f x = specPts Y (f.pt ((specPts X).symm x)) := rfl

lemma act_specPts (f : special X ⟶ special Y) (x : (special X).ratPt) :
    act f (specPts X x) = specPts Y (f.pt x) :=
  congrArg (fun y => specPts Y (f.pt y)) ((specPts X).symm_apply_apply x)

lemma up_act (f : special X ⟶ special Y) (x : Pts X) :
    (specPts Y).symm (act f x) = f.pt ((specPts X).symm x) :=
  (specPts Y).symm_apply_apply _

lemma act_id (x : Pts X) : act (𝟙 _) x = x := by
  rw [act_def, SFT.pt_id, Equiv.apply_symm_apply]

lemma act_comp (f : special X ⟶ special Y) (g : special Y ⟶ special Z)
    (x : Pts X) : act (f ≫ g) x = act g (act f x) := by
  rw [act_def, SFT.pt_comp, act_def, up_act]

lemma act_red (f : X ⟶ Y) (x : Pts X) : act (red f) x = f.pt x := by
  obtain ⟨x,rfl⟩ := (specPts X).surjective x
  rw [act_specPts]
  exact (red_comm f).rat_pt x

lemma up_red (f : X ⟶ Y) (x : Pts X) :
    (specPts Y).symm (f.pt x) = (red f).pt ((specPts X).symm x) :=
  by rw [← act_red, up_act]

lemma act_pow (f : SpecEnd X) (n : ℕ) :
    act (f^n) = (act f)^[n] := by
  induction n with
  | zero =>
    rw [pow_zero,CategoryTheory.End.one_def,Function.iterate_zero]
    exact funext act_id
  | succ n ih =>
    rw [pow_succ,CategoryTheory.End.mul_def,Function.iterate_succ]
    exact funext fun x => (act_comp f (f^n) x).trans (congrFun ih _)

attribute [scoped simp] act_id act_comp act_red

instance [Smooth X.π] : Smooth (special X).π :=
  MorphismProperty.of_isPullback (specCart X).pb inferInstance

instance [Smooth X.π] : AlgebraicGeometry.IsReduced (special X).X :=
  Smooth.isReduced (special X).π

lemma spec_ext [Smooth X.π] {f g : special X ⟶ special Y}
    (h : ∀ x, act f x = act g x) : f = g :=
  SFT.Hom.ext_ratPt _ _ fun x => (specPts Y).injective (by
    rw [← act_specPts, ← act_specPts, h])

lemma spec_lift [Smooth X.π] (f : special X ⟶ special Z)
    (i : special Y ⟶ special Z) [IsClosedImmersion i.hom]
    (h : ∀ x, act f x ∈ Set.range (act i)) :
    ∃ g : special X ⟶ special Y, g ≫ i = f := by
  refine SFT.exists_lift_of_ratPt f i fun x => ?_
  obtain ⟨y,hy⟩ := h (specPts X x)
  obtain ⟨y,rfl⟩ := (specPts Y).surjective y
  rw [act_specPts,act_specPts] at hy
  exact ⟨y,(specPts Z).injective hy⟩

/-- Fixed k-points. -/
abbrev Fixed (f : SpecEnd X) := {x : Pts X // act f x = x}

def count (f : SpecEnd X) : ℕ := Nat.card (Fixed f)

/-! ## Constants -/

def konst (X : SchFT S.O) (y : Pts Y) : special X ⟶ special Y :=
  (special X).toBase ≫ (special Y).sectionEquiv ((specPts Y).symm y)

lemma act_konst (y : Pts Y) (x : Pts X) : act (konst X y) x = y := by
  rw [act_def,konst,SFT.pt_comp,SFT.pt_sectionEquiv,Equiv.apply_symm_apply]

lemma konst_as (y : Pts Y) [Smooth X.π] :
    konst X y = red X.toBase ≫ konst S.bot y :=
  spec_ext fun x => by rw [act_konst, act_comp, act_konst]

/-! ## Products -/

def specProdIso (X Y : SchFT S.O) : special (X.prod Y) ≅ (special X).prod (special Y) :=
  SFT.baseChangeProdIso X Y (Sp.map S.σ)

lemma prodIso_fst (X Y : SchFT S.O) :
    (specProdIso X Y).inv ≫ red (X.fst Y) = SFT.fst _ _ :=
  SFT.baseChangeProdIso_inv_fst X Y _

lemma prodIso_snd (X Y : SchFT S.O) :
    (specProdIso X Y).inv ≫ red (X.snd Y) = SFT.snd _ _ :=
  SFT.baseChangeProdIso_inv_snd X Y _

def specPair (f : special X ⟶ special Y) (g : special X ⟶ special Z) :
    special X ⟶ special (Y.prod Z) :=
  SFT.pair f g ≫ (specProdIso Y Z).inv

lemma pair_fst (f : special X ⟶ special Y) (g : special X ⟶ special Z) :
    specPair f g ≫ red (Y.fst Z) = f := by
  rw [specPair, Category.assoc, prodIso_fst, SFT.pair_fst]

lemma pair_snd (f : special X ⟶ special Y) (g : special X ⟶ special Z) :
    specPair f g ≫ red (Y.snd Z) = g := by
  rw [specPair, Category.assoc, prodIso_snd, SFT.pair_snd]

lemma act_pair (f : special X ⟶ special Y) (g : special X ⟶ special Z) (x : Pts X) :
    act (specPair f g) x = SFT.pairPt (act f x) (act g x) := by
  apply SFT.prod_pt_ext
  · rw [SFT.fst_pairPt, ← act_red, ← act_comp, pair_fst]
  · rw [SFT.snd_pairPt, ← act_red, ← act_comp, pair_snd]

lemma spec_prod_pb (X Y : SchFT S.O) :
    IsPullback (red (X.fst Y)).hom (red (X.snd Y)).hom (special X).π (special Y).π := by
  refine .of_right ?_ (by rw [SFT.Hom.over, SFT.Hom.over]) (specCart X).pb
  rw [(red_comm (X.fst Y)).eq, ← (specCart Y).over]
  exact (red_comm (X.snd Y)).pb.paste_horiz (X.prod_pb Y)

def specProd (f : SpecEnd X) (g : SpecEnd Y) : SpecEnd (X.prod Y) :=
  specPair (red (X.fst Y) ≫ f) (red (X.snd Y) ≫ g)

lemma prod_fst (f : SpecEnd X) (g : SpecEnd Y) :
    specProd f g ≫ red (X.fst Y) = red (X.fst Y) ≫ f := pair_fst ..

lemma prod_snd (f : SpecEnd X) (g : SpecEnd Y) :
    specProd f g ≫ red (X.snd Y) = red (X.snd Y) ≫ g := pair_snd ..

lemma act_prod (f : SpecEnd X) (g : SpecEnd Y) (x : Pts (X.prod Y)) :
    act (specProd f g) x =
      SFT.pairPt (act f ((X.fst Y).pt x)) (act g ((X.snd Y).pt x)) := by
  rw [specProd, act_pair, act_comp, act_comp, act_red, act_red]

def fixedProd (f : SpecEnd X) (g : SpecEnd Y) :
    Fixed (specProd f g) ≃ Fixed f × Fixed g where
  toFun x :=
    (⟨(X.fst Y).pt x.val, by
      have h := congrArg (X.fst Y).pt x.property
      rwa [act_prod, SFT.fst_pairPt] at h⟩,
     ⟨(X.snd Y).pt x.val, by
      have h := congrArg (X.snd Y).pt x.property
      rwa [act_prod, SFT.snd_pairPt] at h⟩)
  invFun p := ⟨SFT.pairPt p.1.val p.2.val, by
    rw [act_prod, SFT.fst_pairPt, SFT.snd_pairPt, p.1.property, p.2.property]⟩
  left_inv x := Subtype.ext (SFT.pairPt_fst_snd x.val)
  right_inv p := Prod.ext (Subtype.ext (SFT.fst_pairPt p.1.val p.2.val))
    (Subtype.ext (SFT.snd_pairPt p.1.val p.2.val))

lemma count_prod (f : SpecEnd X) (g : SpecEnd Y) :
    count (specProd f g) = count f * count g :=
  (Nat.card_congr (fixedProd f g)).trans (Nat.card_prod _ _)

lemma fixed_konst (x : Pts X) : Nonempty (Unique (Fixed (konst X x))) := by
  refine ⟨{ default := ⟨x, act_konst x x⟩, uniq := fun y => ?_ }⟩
  exact Subtype.ext (y.property.symm.trans (act_konst x y.val))

lemma count_konst (x : Pts X) : count (konst X x) = 1 := by
  obtain ⟨_⟩ := fixed_konst x
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-! ## Maps constant on infinitesimals -/

/-- Zero relative differential, expressed with local points. -/
def FlatJet {T : Scheme.{0}} {A B : SFT T} (f : A ⟶ B) : Prop :=
  ∀ ⦃R R' : Type⦄ [CommRing R] [IsLocalRing R] [CommRing R'] (i : R →+* R'),
    RingHom.ker i ^ 2 = ⊥ → ∀ {s : T.pt R} (x y : A.pt s),
      x.map i = y.map i → f.pt x = f.pt y

lemma FlatJet.pre {T : Scheme.{0}} {A B C : SFT T} {g : B ⟶ C}
    (hg : FlatJet g) (f : A ⟶ B) : FlatJet (f ≫ g) := by
  intro R R' _ _ _ i hi s x y h
  rw [SFT.pt_comp,SFT.pt_comp]
  apply hg i hi
  rw [← SFT.Hom.pt_map,← SFT.Hom.pt_map,h]

lemma FlatJet.konst' (X : SchFT S.O) (y : Pts Y) : FlatJet (konst X y) := by
  unfold konst
  intro R R' _ _ _ i hi s a b h
  rw [SFT.pt_comp,SFT.pt_comp]
  exact congrArg _ (Subsingleton.elim ((special X).toBase.pt a) ((special X).toBase.pt b))

lemma FlatJet.pair {f : special X ⟶ special Y} {g : special X ⟶ special Z}
    (hf : FlatJet f) (hg : FlatJet g) :
    FlatJet (specPair f g) := by
  intro R R' _ _ _ i hi s a b h
  rw [specPair,SFT.pt_comp,SFT.pt_comp,SFT.pair_pt,SFT.pair_pt,
    hf i hi a b h, hg i hi a b h]

lemma FlatJet.prod {f : SpecEnd X} {g : SpecEnd Y} (hf : FlatJet f) (hg : FlatJet g) :
    FlatJet (specProd f g) :=
  (hf.pre _).pair (hg.pre _)

/-- Trace-map condition. -/
structure IsTraceable (f : SpecEnd X) : Prop where
  jet : FlatJet f
  finite : Finite (Fixed f)

lemma traceable_konst (x : Pts X) : IsTraceable (konst X x) where
  jet := FlatJet.konst' X x
  finite := by obtain ⟨_⟩ := fixed_konst x; infer_instance

lemma IsTraceable.prod {f : SpecEnd X} {g : SpecEnd Y}
    (hf : IsTraceable f) (hg : IsTraceable g) : IsTraceable (specProd f g) where
  jet := hf.jet.prod hg.jet
  finite := by
    have := hf.finite
    have := hg.finite
    exact Finite.of_equiv _ (fixedProd f g).symm

/-! ## Dimension -/

section

variable {T : Scheme.{0}} {A B : SFT T}

scoped instance : Smooth (SFT.base T).π := inferInstanceAs (Smooth (𝟙 T))
scoped instance : IsProjective (SFT.base T).π := inferInstanceAs (IsProjective (𝟙 T))

scoped instance [Smooth A.π] [Smooth B.π] : Smooth (A.prod B).π := by
  have : Smooth (A.fst B).hom :=
    MorphismProperty.of_isPullback (A.prod_pb B).flip inferInstance
  rw [← (A.fst B).over]
  infer_instance

scoped instance [IsProjective A.π] [IsProjective B.π] : IsProjective (A.prod B).π := by
  have : IsProjective (A.fst B).hom :=
    MorphismProperty.of_isPullback (A.prod_pb B).flip inferInstance
  rw [← (A.fst B).over]
  infer_instance

/-- Relative dimension d (for a smooth scheme). -/
def Dim (A : SFT T) (d : ℕ) : Prop := ∀ x, A.π.rdim x = d

variable {d e : ℕ}

lemma dim_base : Dim (SFT.base T) 0 := fun x => Scheme.Hom.rdim_of_etale (𝟙 T) x

lemma Dim.prod [Smooth A.π] [Smooth B.π] (ha : Dim A d) (hb : Dim B e) :
    Dim (A.prod B) (d+e) := by
  intro x
  have : Smooth (A.snd B).hom :=
    MorphismProperty.of_isPullback (A.prod_pb B) inferInstance
  rw [← (A.snd B).over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_baseChange (A.prod_pb B),
    ha,hb]

lemma Dim.cart {T' : Scheme.{0}} {A' : SFT T'} {u : T' ⟶ T}
    [Smooth A.π] (h : Dim A d) (a : SFT.Cart u A' A) :
    Dim A' d :=
  fun x => (Scheme.Hom.rdim_baseChange a.pb x).trans (h _)

lemma Dim.etale [Smooth A.π] (h : Dim A d) (b : B ⟶ A) [Etale b.hom] :
    Dim B d := by
  intro x
  rw [← b.over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add,h]

lemma dim_rel (ι : Type) [Finite ι] : Dim (PSpace.rel ι T) (Nat.card ι - 1) :=
  PSpace.rdim_rel

lemma Setting.dim_P (S : Setting) (d : ℕ) : Dim (S.P d) d := by
  simpa using dim_rel (T := Sp S.O) (Fin (d+1))

end

end OAI.NumberTheory.Transcendence.Deep.Weil
