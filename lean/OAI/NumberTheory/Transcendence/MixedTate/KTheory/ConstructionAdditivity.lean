module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionRaw
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Edgewise
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.Model

/-!
# Additivity

We prove additivity by moving flags apart on the edgewise subdivision.
For a short exact sequence of exact functors F ↪ G ↠ H,
pushout gives an exact functor on the arrow category,

`(X → Y) ↦ G(X) ∐_{F(X)} F(Y)`.

So to compare G with the split functor we just need to compare the
two sections sending X to X --id→ X and X --0→ X.

We also assemble the additive model `model` (including its natural
trace and continuity) and show how to deduce the boundary formula
in the interface from additivity.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Simplicial

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open SC Cx PCat

abbrev Arr (C : PCat) := dia (Fin 2) C

variable {C D : PCat}

namespace Arr

abbrev p (C) : Arr C ⟶ C := atObj 0
abbrev q (C) : Arr C ⟶ C := atObj 1

def τ (C) : (p C).F ⟶ (q C).F :=
  (evaluation (Fin 2) C).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))

open CategoryTheory.Functor

def edge (f g : C ⟶ D) (t : f.F ⟶ g.F) : C ⟶ Arr D :=
  ⟨Functor.flip (ComposableArrows.mk₁ t), (isExactFn_eval_iff _).mpr fun j => by
    fin_cases j
    · exact f.exact
    · exact g.exact⟩

lemma edge_p (f g : C ⟶ D) (t : f.F ⟶ g.F) : edge f g t ≫ p D = f := rfl
lemma edge_q (f g : C ⟶ D) (t : f.F ⟶ g.F) : edge f g t ≫ q D = g := rfl

lemma edge_tau (f g : C ⟶ D) (t : f.F ⟶ g.F) :
    whiskerLeft (edge f g t).F (τ D) = t := rfl

def bend (C) (n : ℤ) : C ⟶ Arr C :=
  edge (𝟙 _) (𝟙 _) (n • 𝟙 _)

lemma ext {f g : C ⟶ Arr D}
    (l : f ≫ p _ = g ≫ p _) (r : f ≫ q _ = g ≫ q _)
    (t : whiskerLeft f.F (τ _) ≍ whiskerLeft g.F (τ _)) :
    f = g := by
  have h : Functor.flip f.F = Functor.flip g.F := by
    refine ComposableArrows.ext₁ (congrArg PCat.Hom.F l) (congrArg PCat.Hom.F r) ?_
    erw [conj_eqToHom_iff_heq]
    · exact t
    · exact congrArg PCat.Hom.F r
  exact PCat.hom_ext (congrArg Functor.flip h)

open Flags
variable {a b c : SimplexCategory}

def toFlags (C) (a) : Arr (cat a C) ⟶ cat a (Arr C) :=
  ⟨_, exact_asFlagFun⟩

def fromFlags (C) (a) : cat a (Arr C) ⟶ Arr (cat a C) :=
  ⟨_, exact_familyFun⟩

lemma round : fromFlags C a ≫ toFlags C a = 𝟙 _ := rfl

/-- An arrow between two restrictions of flags. -/
def trans (C : PCat) (α β : a ⟶ b)
    (h : ∀ i, α.toOrderHom i ≤ β.toOrderHom i) :
    (res C α).F ⟶ (res C β).F where
  app X := ⟨whiskerRight
    (show Slot.functor α ⟶ Slot.functor β from
      ⟨fun _ => homOfLE ⟨h _, h _⟩, fun _ _ _ => rfl⟩)
    X.obj⟩
  naturality _ _ f := hom_ext fun _ => (f.hom.naturality _).symm

/-- Restrict along α, β and use n times the tautological arrow. -/
def cross (C) (n : ℤ) (α β : a ⟶ b)
    (h : ∀ i, α.toOrderHom i ≤ β.toOrderHom i) :
    cat b C ⟶ cat a (Arr C) :=
  edge (res C α) (res C β) (n • trans C α β h) ≫ toFlags C a

lemma ext_flags {X : PCat} {f g : X ⟶ cat a (Arr C)}
    (e : f ≫ fromFlags C a = g ≫ fromFlags C a) : f = g :=
  congrArg (· ≫ toFlags C a) e

variable (C) (n : ℤ)

lemma cross_res (α β : a ⟶ b) (h) (γ : c ⟶ a) :
    cross C n α β h ≫ res _ γ =
      cross C n (γ ≫ α) (γ ≫ β) (fun _ => h _) :=
  ext_flags (Arr.ext rfl rfl .rfl)

lemma res_cross (α β : a ⟶ b) (h) (γ : b ⟶ c) :
    res _ γ ≫ cross C n α β h =
      cross C n (α ≫ γ) (β ≫ γ) (fun i => γ.toOrderHom.monotone (h i)) :=
  ext_flags (Arr.ext rfl rfl .rfl)

lemma trans_self (α : a ⟶ b) : trans C α α (fun _ => le_rfl) = 𝟙 _ := by
  ext X s
  exact X.obj.map_id _

lemma cross_self (α : a ⟶ b) :
    cross C n α α (fun _ => le_rfl) = res _ α ≫ push _ (bend C n) := by
  rw [cross, trans_self]
  exact ext_flags (Arr.ext rfl rfl .rfl)

lemma cross_gap (α β : a ⟶ b) (h : ∀ i j, α.toOrderHom i ≤ β.toOrderHom j) :
    cross C n α β (fun _ => h _ _) = cross C 0 α β (fun _ => h _ _) := by
  have van : trans C α β (fun _ => h _ _) = 0 := by
    ext X s
    exact gap_zero X.obj (isFlag X).diag_zero (h _ _) _
  rw [cross, cross, van, smul_zero, smul_zero]

lemma cross_congr {α β α' β' : a ⟶ b}
    (hl : α = α') (hr : β = β') (h h') :
    cross C n α β h = cross C n α' β' h' := by cases hl; cases hr; rfl

open SC.Edgewise Raw Opposite

/-- While the first restriction stays at `inL` (early),
slide the second restriction up to `inR` (late), where the
arrow will be zero for all n. -/
def swing (θ : a ⟶ ⦋1⦌) : Flags.cat (Edgewise.cat a a) C ⟶ Flags.cat a (Arr C) :=
  cross C n _ _ (inL_le_slide θ)

lemma swing_nat (θ : a ⟶ ⦋1⦌) (α : b ⟶ a) :
    swing C n θ ≫ res _ α =
      res _ (catMap α α) ≫ swing C n (α ≫ θ) := by
  rw [swing, swing, cross_res, res_cross]
  exact cross_congr _ _ (inL_catMap ..).symm (slide_nat ..) _ _

lemma swing_start :
    swing C n (SimplexCategory.const a _ 0) = res _ (inL a a) ≫ push _ (bend C n) := by
  rw [← cross_self]; exact cross_congr _ _ rfl slide_zero _ _

lemma swing_end :
    swing C n (SimplexCategory.const a _ 1) = swing C 0 (SimplexCategory.const a _ 1) :=
  (cross_congr C n rfl slide_one _ _).trans
    ((cross_gap C n _ _ (fun i j => (separate i j).le)).trans
      (cross_congr C 0 rfl slide_one.symm _ _))

def move (a : SimplexCategory) (θ : a ⟶ ⦋1⦌)
    (X : (sd (Raw.diag C)).obj (op a)) : (Raw.diag (Arr C)).obj (op a) :=
  vertexFun (inL a a) ⋙ X ⋙ (swing C n θ).F.core

lemma move_nat (θ : a ⟶ ⦋1⦌) (α : b ⟶ a) (X : (sd (Raw.diag C)).obj (op a)) :
    (Raw.diag (Arr C)).map α.op (move C n a θ X) =
      move C n b (α ≫ θ) ((sd (Raw.diag C)).map α.op X) := by
  change vertexFun (α ≫ inL a a) ⋙ X ⋙ (swing C n θ ≫ res _ α).F.core = _
  rw [swing_nat, ← inL_catMap α α]
  rfl

def stop : sd (Raw.diag C) ⟶ Raw.diag (Arr C) where
  app _ := ↾move C 0 _ (SimplexCategory.const _ _ 1)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun X =>
    (move_nat C 0 (SimplexCategory.const _ _ 1) f.unop X).symm

lemma move_H (i : ℤ) :
    (rhMap (early _ ≫ diagMap (bend C n)) : rh _ i →+ _) = rhMap (stop C) :=
  family_eq_H ℚ _ _ (move C n) (move_nat C n)
    (fun _ _ => by rw [move, swing_start]; rfl)
    (fun _ _ => by rw [move, swing_end]; rfl) i

theorem raw_bend (i : ℤ) :
    (raw.map (bend C 1)).H i = (raw.map (bend C 0)).H i := by
  rw [H_iff]
  ext x
  obtain ⟨x,rfl⟩ := (early_qiso _ ℚ i).2 x
  change rhMap _ (rhMap (early _) x) = rhMap _ (rhMap (early _) x)
  rw [← rhMap_comp, ← rhMap_comp, move_H, move_H]

end Arr

open Arr
open CategoryTheory.Functor (whiskerLeft whiskerRight)

section

variable [IsExact C] [IsExact D] {f g h : C ⟶ D} {u : f.F ⟶ g.F} {v : g.F ⟶ h.F}
  (ses : SES u v)
include ses

lemma deformation_maps :
    ∃ r : Arr C ⟶ D, ∀ n : ℤ,
      ∃ (j : f.F ⟶ (bend C n ≫ r).F) (k : (bend C n ≫ r).F ⟶ h.F)
        (b : g.F ⟶ (bend C n ≫ r).F),
      SES j k ∧ u ≫ b = (n • 𝟙 f.F) ≫ j ∧ b ≫ k = v := by
  obtain ⟨r,m,j,k,S,e,t⟩ :=
    ((IsExactFn.before (p C).F).map ses).push (whiskerRight (τ C) f.F)
  refine ⟨⟨r,t.exactMid (q C ≫ f).exact (p C ≫ h).exact⟩,
    fun n => ⟨_, _, whiskerLeft (bend C n).F m, (IsExactFn.before (bend C n).F).map t,
      ?_, congrArg (whiskerLeft (bend C n).F) e⟩⟩
  ext x
  have b : f.F.map (n • 𝟙 x) = n • 𝟙 (f.F.obj x) := by
    rw [f.F.map_zsmul, f.F.map_id]
  exact (NatTrans.congr_app S.comm ((bend C n).F.obj x)).trans
    (congrArg (fun z => z ≫ j.app ((bend C n).F.obj x)) b)

lemma deformation :
    ∃ r : Arr C ⟶ D,
      Nonempty (g.F ≅ (bend C 1 ≫ r).F) ∧
      Nonempty ((bend C 0 ≫ r).F ≅ (plus f h).F) := by
  obtain ⟨r,e⟩ := deformation_maps ses
  refine ⟨r, ?_, ?_⟩
  · obtain ⟨j,k,b,t,l,w⟩ := e 1
    rw [one_smul] at l
    have := ses.isIsoMid t l ((Category.comp_id _).trans w.symm)
    exact ⟨asIso b⟩
  · obtain ⟨j,k,b,t,l,w⟩ := e 0
    rw [zero_smul, zero_comp] at l
    obtain ⟨a,ha⟩ := ses.descend _ l
    obtain ⟨d,-⟩ := t.split a (ses.surj.cancel.mp (by rw [← Category.assoc, ha, w, Category.comp_id]))
    exact ⟨d.iso (plusData f h)⟩

theorem raw_additivity (i : ℤ) :
    (raw.map g).H i = (raw.map (plus f h)).H i := by
  obtain ⟨r,⟨a⟩,⟨b⟩⟩ := deformation ses
  rw [raw.H_iso a, ← raw.H_iso b, raw.map_comp, raw.map_comp, comp_H, comp_H, raw_bend]

end

namespace PChain

def Additive (P : PChain) : Prop :=
  ∀ {C D : PCat} [IsExact C] [IsExact D] {f g h : C ⟶ D}
    {u : f.F ⟶ g.F} {v : g.F ⟶ h.F}, SES u v → ∀ i,
    (P.map g).H i = (P.map f).H i + (P.map h).H i

variable {P : PChain}

lemma Additive.shift (h : P.Additive) (n) : (P.shift n).Additive := by
  intro C D _ _ f g k u v s i
  change ((P.map g).shift n).H i = ((P.map f).shift n).H i + ((P.map k).shift n).H i
  ext x
  apply (Cx.shift.HEquiv _ rfl).injective
  simp [h s]

lemma unit_qiso (P : PChain) [HasZeroObject C] :
    (P.unit.app C).Qiso :=
  P.qiso Adjoin.unit_equiv

lemma Additive.adjoin (h : P.Additive) : P.adjoin.Additive := by
  intro C D _ _ f g k u v s i
  ext x
  obtain ⟨x,rfl⟩ := (P.unit_qiso i).2 x
  simp [P.unit.natural_H, h s]

end PChain

lemma W_additive : W.Additive := by
  intro C D _ _ f g k u v s i
  rw [W_eq_of_raw (raw_additivity s i), W_plus]

/-! ## K and its trace -/

@[implicit_reducible] def sw := W.shift (-1)

/-- The final complex. -/
@[implicit_reducible] def k := sw.adjoin

lemma k_pointed : k.Pointed := (W_pointed.shift _ _).adjoin

lemma k_additive : k.Additive := PChain.Additive.adjoin (W_additive.shift _)

open Raw PChain

def shiftedProj : Map shifted sw := WProj.shift _

variable {i : ℤ} {z : C} {z' : D}

def swSigma (hz : IsZero z) : coreChains.obj C ⟶ sw.obj C :=
  sigma hz ≫ shiftedProj.app C

lemma swSigma_map (hz : IsZero z) (f : C ⟶ D)
    (hz' : IsZero z') (e : f.F.obj z = z') :
    swSigma hz ≫ sw.map f = coreChains.map f ≫ swSigma hz' := by
  rw [swSigma, swSigma, Category.assoc, ← shiftedProj.naturality,
    ← Category.assoc, sigma_map hz f hz' e, Category.assoc]

/-- The trace generator from core chains, strictly natural using
formal zeros. -/
def kSigma (C : PCat) : coreChains.obj C ⟶ k.obj C :=
  coreChains.unit.app C ≫ swSigma (C := Adjoin.functor.obj C) (Adjoin.zero C)

lemma kSigma_map (f : C ⟶ D) :
    kSigma C ≫ k.map f = coreChains.map f ≫ kSigma D := by
  change (_ ≫ swSigma (C := Adjoin.functor.obj C) _) ≫ sw.map (Adjoin.functor.map f) = _
  rw [Category.assoc, swSigma_map (hz' := Adjoin.zero D) (e := rfl), ← Category.assoc]
  erw [← coreChains.unit.naturality f]
  rfl

lemma swSigma_prism (hz : IsZero z) (u : Cell C D)
    (hz' : IsZero z') (l : u.src.F.obj z = z') (r : u.tgt.F.obj z = z')
    (x : (coreChains.obj C).E i) :
    (sw.prism u).s i ((swSigma hz).f i x) =
      (swSigma hz').f _ ((coreChains.prism u).s i x) := by
  simp only [swSigma, comp_f, AddMonoidHom.comp_apply]
  rw [shiftedProj.comm, sigma_prism hz u hz' l r]

lemma kSigma_prism (u : Cell C D) (x : (coreChains.obj C).E i) :
    (k.prism u).s i ((kSigma C).f i x) =
      (kSigma D).f _ ((coreChains.prism u).s i x) := by
  change (sw.prism (Adjoin.cell u)).s i
    ((swSigma (C := Adjoin.functor.obj C) (Adjoin.zero C)).f i ((coreChains.unit.app C).f i x)) = _
  erw [swSigma_prism _ _ (Adjoin.zero D) rfl rfl]
  exact congrArg _ (coreChains.unit.comm u x)

abbrev kProj : Map shifted.adjoin k := shiftedProj.adjoin

variable {I J : Type} [Groupoid.{0} I] [Groupoid.{0} J]

lemma zs (C : PCat) :
    @IsZero (Adjoin.functor.obj C) _ Adjoin.star := Adjoin.zero C

lemma proj_sigma (F : J ⥤ C) :
    (via (C := Adjoin.functor.obj C) (F ⋙ (Adjoin.unit C).F) ≫ sigma (zs C)) ≫ kProj.app C =
      via F ≫ kSigma C := by
  erw [via_post F (Adjoin.unit C)]; rfl

def kSigmaAdd {F G H : J ⥤ C} {u : F ⟶ G} {v : G ⟶ H} (s : SES u v) :
    Homotopy (via G ≫ kSigma C) ((via F ≫ kSigma C) + (via H ≫ kSigma C)) :=
  ((sigmaAdd (zs C) ((Adjoin.unit C).exact.after.map s)).post (kProj.app C)).changeDiff (by
    erw [Cx.Hom.comp_add, ← proj_sigma G, ← proj_sigma F, ← proj_sigma H]; rfl)

section
variable {F G H : J ⥤ C} {u : F ⟶ G} {v : G ⟶ H} (s : SES u v)

lemma kSigmaAdd_s (x : (bar J).E i) :
    (kSigmaAdd s).s i x =
      (kProj.app C).f _ ((sigmaAdd (zs C) ((Adjoin.unit C).exact.after.map s)).s i x) := rfl

lemma kSigmaAdd_pre (L : I ⥤ J) (x : (bar I).E i) :
    (kSigmaAdd ((IsExactFn.before L).map s)).s i x =
      (kSigmaAdd s).s i ((barMap L).f i x) := by
  rw [kSigmaAdd_s, kSigmaAdd_s]
  exact congrArg ((kProj.app C).f _) (sigmaAdd_pre (zs C)
    ((Adjoin.unit C).exact.after.map s) L x)

lemma kSigmaAdd_post (f : C ⟶ D) (x : (bar J).E i) :
    (kSigmaAdd (f.exact.after.map s)).s i x =
      (k.map f).f _ ((kSigmaAdd s).s i x) := by
  rw [kSigmaAdd_s, kSigmaAdd_s, kProj.natural]
  exact congrArg ((kProj.app D).f _) (sigmaAdd_post (zs C)
    ((Adjoin.unit C).exact.after.map s) (Adjoin.functor.map f) (zs D) rfl x)

end

/-- Compute kSigma with no adjoined object in the presence of a zero object. -/
lemma kSigma_compute [HasZeroObject C] (i : ℤ) :
    ∃ z, ∃ hz : IsZero z, ∃ g : k.obj C ⟶ sw.obj C,
      g.Qiso ∧ ∀ x, g.H i ((kSigma C).H i x) = (swSigma hz).H i x := by
  have e : IsExactEquiv (Adjoin.unit C).F := Adjoin.unit_equiv
  have := e.equiv
  let f : Adjoin.functor.obj C ⟶ C := ⟨_, e.inv.exact⟩
  have hz := f.exact.map_zero (zs C)
  refine ⟨_, hz, sw.map f, sw.qiso e.inv, fun x => ?_⟩
  have h : (kSigma C ≫ sw.map f).H i = (swSigma hz).H i := by
    change ((coreChains.map (Adjoin.unit C) ≫ _) ≫ _).H i = _
    erw [Category.assoc, swSigma_map (zs C) f hz rfl, ← Category.assoc,
      ← coreChains.map_comp, comp_H, coreChains.H_iso (g := 𝟙 C)
        (Adjoin.unit C).F.asEquivalence.unitIso.symm, coreChains.map_id, id_H]
    rfl
  rw [comp_H] at h
  exact DFunLike.congr_fun h x

/-! ## Unbundling -/

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open Cx PCat SC
variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
variable {D : Type} [SmallCategory D] [Preadditive D] [Probes D]

namespace PChain
variable (P : PChain)

open scoped Classical

def totalMap (F : C ⥤ D) : P.obj (of C) ⟶ P.obj (of D) :=
  if h : IsExactFn F then P.map ⟨_, h⟩ else 0

variable {F G : C ⥤ D}

lemma totalMap_eq (h : IsExactFn F) :
    P.totalMap F = P.map ⟨_, h⟩ :=
  dite_eq_left h

def totalPrism (e : F ≅ G) : Homotopy (P.totalMap G) (P.totalMap F) :=
  if h : IsExactFn F then
    (P.prism ⟨⟨_, h⟩, ⟨_, h.of_iso e⟩, e⟩).changeDiff
      (by rw [P.totalMap_eq h, P.totalMap_eq (h.of_iso e)])
  else
    .ofEq (by rw [totalMap, totalMap, dite_eq_right h, dite_eq_right (fun h' => h (h'.of_iso e.symm))])

lemma totalPrism_eq (h : IsExactFn F) (e : F ≅ G) (i) :
    (P.totalPrism e).s i = (P.prism ⟨⟨_, h⟩, ⟨_, h.of_iso e⟩, e⟩).s i := by
  rw [totalPrism, dite_eq_left h]
  rfl

@[implicit_reducible] def data (p : P.Pointed) : ExactKData where
  K C := P.obj (of C)
  rational _ := P.rat _
  map := P.totalMap
  map_id _ := (P.totalMap_eq .id).trans (P.map_id _)
  map_comp h g := by
    rw [P.totalMap_eq h, P.totalMap_eq g, P.totalMap_eq (h.comp g), ← P.map_comp]
    rfl
  map_zero h := (P.totalMap_eq (.of_isZero h)).trans (p.zero h)
  prism := P.totalPrism
  prism_left l f e _ x := by
    rw [P.totalPrism_eq (l.comp f), P.totalPrism_eq f, P.totalMap_eq l, ← P.pre]; rfl
  prism_right f r e _ x := by
    rw [P.totalPrism_eq (f.comp r), P.totalPrism_eq f, P.totalMap_eq r, ← P.post]; rfl
  prism_zero f e i := (P.totalPrism_eq (.of_isZero f) e i).trans (p.prism_zero _ f _)

@[implicit_reducible] def additiveK (p : P.Pointed) (a : P.Additive) : AdditiveK where
  toExactKData := P.data p
  additivity f g h u v s i := by
    dsimp only [data]
    rw [P.totalMap_eq f, P.totalMap_eq g, P.totalMap_eq h]
    exact a ((ses_app_iff u v).mpr s) _

end PChain

/-- The model of K-theory with additivity and traces. -/
@[implicit_reducible]
def model : TraceK where
  toAdditiveK := k.additiveK k_pointed k_additive
  sigma C := kSigma (of C)
  sigma_map h := by
    dsimp only [PChain.additiveK, PChain.data]
    rw [k.totalMap_eq h, kSigma_map]
    rfl
  sigma_prism e h _ x := by
    dsimp only [PChain.additiveK, PChain.data]
    rw [k.totalPrism_eq h, kSigma_prism]
    rfl
  sigmaAdd {J _ C _ _ _ F G H} u v s := kSigmaAdd (C := of C) ((ses_app_iff u v).mpr s)
  sigmaAdd_left {I _ J _ C _ _ _} L {F G H} u v s _ x := kSigmaAdd_pre (C := of C) ((ses_app_iff u v).mpr s) L x
  sigmaAdd_right {J _ C _ _ _ D _ _ _ R} r {F G H} u v s _ x := by
    dsimp only [PChain.additiveK, PChain.data]
    rw [k.totalMap_eq r]
    exact (kSigmaAdd_post (C := of C) (D := of D) ((ses_app_iff u v).mpr s) ⟨_, r⟩ x)

lemma model_map {F : C ⥤ D} (h : IsExactFn F) :
    model.map F = k.map (show of C ⟶ of D from ⟨_, h⟩) :=
  k.totalMap_eq h

lemma model_prism {F G : C ⥤ D} (h : IsExactFn F) (e : F ≅ G) (i) :
    (model.prism e).s i = (k.prism (C := of C) (D := of D) ⟨⟨_, h⟩, ⟨_, h.of_iso e⟩, e⟩).s i :=
  k.totalPrism_eq h e i

open PChain

lemma k_finitary_source :
    ∃ P : PChain, P.Finitary ∧ ∃ a : Map P k, ∀ C, (a.app C).Qiso := by
  refine ⟨_, (raw_finitary.select.shift (-1)).adjoin, (interimProj.val.shift (-1)).adjoin, fun _ => ?_⟩
  exact (Cx.Hom.qiso_shift _).mpr (interimProj.property _)

variable {I : Type} (S : I → ObjectProperty C)
  (dir : Directed (· ≤ ·) S)
  (cover : ∀ x, ∃ j, S j x)
include dir cover

lemma union_surj [Nonempty I] {i : ℤ} (x : (model.K C).H i) :
    ∃ j y, (model.map (S j).ι).H i y = x := by
  obtain ⟨P,hP,a,ha⟩ := k_finitary_source
  obtain ⟨j,y,e⟩ := PChain.union_surj (C := of C) S dir cover a hP ha x
  refine ⟨j,y,?_⟩
  rw [model_map (.full_ι _)]
  exact e

lemma union_zero (s : I) {i : ℤ} (x : (model.K (S s).FullSubcategory).H i)
    (h : (model.map (S s).ι).H i x = 0) :
    ∃ j, ∃ le : S s ≤ S j, (model.map (ObjectProperty.ιOfLE le)).H i x = 0 := by
  obtain ⟨P,hP,a,ha⟩ := k_finitary_source
  rw [model_map (.full_ι _)] at h
  obtain ⟨j,l,e⟩ := PChain.union_zero (C := of C) S dir cover a hP ha x h
  refine ⟨j,l,?_⟩
  rw [model_map (F := ObjectProperty.ιOfLE l) (ofLE (C := of C) l).exact]
  exact e

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction

/-! ## The boundary formula

Reduce to additivity for an arrow category. There is a natural map to
the fiber defined by the prism on the isomorphism; an exact sequence
of arrows gives the identity in this fiber.
-/

namespace Boundary
open Cx PCat Arr

variable {C D E : PCat} (f : C ⟶ D)

def weak : ObjectProperty (Arr C) := fun X => IsIso (f.F.map ((τ C).app X))

lemma closedExt : ClosedExt (weak f) where
  zero x :=
    ⟨0, ((p C ≫ f).exact.map_zero x).eq_of_src .., ((q C ≫ f).exact.map_zero x).eq_of_src ..⟩
  middle {X Y Z a b} s := by
    let t := Functor.whiskerRight (τ C) f.F
    intro (l : IsIso (t.app X)) (r : IsIso (t.app Z))
    exact ((p C ≫ f).exact.map s).isIsoMid ((q C ≫ f).exact.map s) (t.naturality a) (t.naturality b)

abbrev arrows := PCat.sub (C := Arr C) (weak f)

instance [IsExact C] : IsExact (arrows f) := (closedExt f).isExact

def left : arrows f ⟶ C := incl _ ≫ p C
def right : arrows f ⟶ C := incl _ ≫ q C

def cell : (left f).F ⋙ f.F ≅ (right f).F ⋙ f.F :=
  let t := Functor.whiskerRight (Functor.whiskerLeft (weak f).ι (τ C)) f.F
  have : IsIso t := (NatTrans.isIso_iff_isIso_app _).mpr (fun X => X.property)
  (asIso t :)

variable (M : AdditiveK)

def compareFiber : M.K (arrows f) ⟶ fiber (M.map f.F) :=
  fiber.lift (M.map (right f).F - M.map (left f).F)
    ((M.prism (cell f)).changeDiff (by
      rw [M.map_comp (right f).exact f.exact, M.map_comp (left f).exact f.exact,
        sub_zero]; ext; simp))

def weight (a : E ⟶ arrows f) : M.K E ⟶ fiber (M.map f.F) :=
  M.map a.F ≫ compareFiber f M

lemma fst_weight (a : E ⟶ arrows f) {i} (x : (M.K E).E i) :
    fiber.fst ((weight f M a).f i x) =
      (M.map (a.F ⋙ (right f).F)).f i x - (M.map (a.F ⋙ (left f).F)).f i x := by
  rw [M.map_comp a.exact (right f).exact, M.map_comp a.exact (left f).exact]
  rfl

lemma snd_weight (a : E ⟶ arrows f) {i} (x : (M.K E).E i) :
    fiber.snd ((weight f M a).f i x) =
      (M.prism (Functor.isoWhiskerLeft a.F (cell f))).s i x :=
  (M.prism_left a.exact ((left f).exact.comp f.exact) _ x).symm

variable {f} {i j : ℤ}

def repeatArrow (f : C ⟶ D) (g : E ⟶ C) (u : g.F ⟶ g.F)
    (h : ∀ x, IsIso (f.F.map (u.app x))) : E ⟶ arrows f :=
  lift _ (Arr.edge g g u) h

lemma repeat_value {g : E ⟶ C} {u : g.F ⟶ g.F}
    (h : ∀ x, IsIso (f.F.map (u.app x))) (e : g.F ⋙ f.F ≅ g.F ⋙ f.F)
    (he : ∀ x, f.F.map (u.app x) = e.hom.app x) (x : (M.K E).E i) :
    (weight f M (repeatArrow f g u h)).f i x = fiber.mk 0 ((M.prism e).s i x) := by
  refine fiber.ext ?_ ?_
  · rw [fst_weight]
    exact sub_self _
  · rw [snd_weight]
    have : Functor.isoWhiskerLeft (repeatArrow f g u h).F (cell f) = e := by
      ext x; exact he x
    rw [this]
    rfl

lemma id_ok (f : C ⟶ D) (g : E ⟶ C) (x) : IsIso (f.F.map (NatTrans.app (𝟙 g.F) x)) := by
  simp; infer_instance

lemma repeat_boundary {g : E ⟶ C} {u : g.F ⟶ g.F}
    (h : ∀ x, IsIso (f.F.map (u.app x))) (e : g.F ⋙ f.F ≅ g.F ⋙ f.F)
    (he : ∀ x, f.F.map (u.app x) = e.hom.app x)
    (d : i+1=j) (x : ((M.K E).shift 1).H i) :
    fiber.δ (M.map f.F) d ((M.loopMap e).H i x) =
      (weight f M (repeatArrow f g (𝟙 g.F) (id_ok f g)) -
        weight f M (repeatArrow f g u h)).H j (shift.HEquiv _ d x) := by
  obtain ⟨x,xz,rfl⟩ := Cx.cl_surj x
  subst j
  rw [Cx.Hom.H_cl _ xz, fiber.δ_cl _ (xz.map _), shift.HEquiv_cl _ xz, reindexH_refl]

  rw [Cx.Hom.H_cl _ ((shift.cycle_val _).mpr xz)]
  congr 1
  rw [Cx.Hom.sub_f, AddMonoidHom.sub_apply, repeat_value M h e he,
    repeat_value M (id_ok f g) (.refl _) (fun x => f.F.map_id _)]
  ext <;> simp [M.loopMap_f, ExactKData.loop]

abbrev zeros (f : C ⟶ D) := PCat.sub (C := C) (Null f.F)
def emb (f : C ⟶ D) : zeros f ⟶ C := incl _

open scoped ZeroObject
variable [IsExact C]

def zero_fn (E C : PCat) [IsExact C] : E ⟶ C := nullFn E (isZero_zero C)

def rightArrow (Q : E ⟶ zeros f) : E ⟶ arrows f :=
  lift _ (Arr.edge (zero_fn E C) (Q ≫ emb f) 0) (fun x =>
    ⟨0,(f.exact.map_zero (isZero_zero C)).eq_of_src ..,(Q.F.obj x).property.eq_of_src ..⟩)

def fiberMap (f : C ⟶ D) : M.K (zeros f) ⟶ fiber (M.map f.F) :=
  fiber.lift (M.map (emb f).F) (.ofEq (M.null_zero f.exact))

lemma right_weight (Q : E ⟶ zeros f) :
    weight f M (rightArrow Q) = M.map Q.F ≫ fiberMap M f := by
  ext i x
  · rw [fst_weight, M.map_zero (F := (rightArrow Q).F ⋙ (left f).F) (fun _ => isZero_zero C)]
    change (M.map (Q.F ⋙ (emb f).F)).f i x - 0 = _
    rw [sub_zero, M.map_comp Q.exact (emb f).exact]; rfl
  · rw [snd_weight, M.prism_zero (F := (rightArrow Q).F ⋙ (left f).F ⋙ f.F) (fun _ => f.exact.map_zero (isZero_zero C))]
    rfl

abbrev flipped (X : E ⟶ arrows f) : ComposableArrows (E ⥤ C) 1 :=
  (X.F ⋙ (weak f).ι).flip

omit [IsExact C] in
def asHom {X Y : E ⟶ arrows f} (u : flipped X ⟶ flipped Y) : X.F ⟶ Y.F where
  app x := ⟨⟨fun j => (u.app j).app x, fun _ _ i => NatTrans.congr_app (u.naturality i) x⟩⟩
  naturality _ _ a := by
    exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun j => (u.app j).naturality a))

variable {g : E ⟶ C} {u : g.F ⟶ g.F} {Q : E ⟶ zeros f}
  {v : g.F ⟶ Q.F ⋙ (Null f.F).ι} (s : ∀ x, SES (u.app x) (v.app x))
include s

lemma arrow_sequence (h : ∀ x, IsIso (f.F.map (u.app x))) :
    ∃ (l : (repeatArrow f g _ (id_ok f g)).F ⟶ (repeatArrow f g u h).F)
      (r : (repeatArrow f g u h).F ⟶ (rightArrow Q).F),
        ∀ x, SES (l.app x) (r.app x) := by
  have e : u ≫ v = 0 := by ext x; exact (s x).comp_zero
  refine ⟨asHom (ComposableArrows.homMk₁ (𝟙 g.F) u rfl),
    asHom (ComposableArrows.homMk₁ 0 v (e.trans (by rw [CategoryTheory.Limits.zero_comp]; rfl))), fun x =>
      (ses_full_iff ..).mpr ((ses_app_iff ..).mpr fun j => ?_)⟩
  fin_cases j
  · exact SES.of_zero_right (isZero_zero C) (𝟙 (g.F.obj x)) _
  · exact s x

variable [IsExact E]

omit s in
lemma weight_add {a b c : E ⟶ arrows f}
    (l : a.F ⟶ b.F) (r : b.F ⟶ c.F) (h : ∀ x, SES (l.app x) (r.app x)) (j) :
    (weight f M a - weight f M b).H j = -(weight f M c).H j := by
  ext x
  simp [weight, M.additivity a.exact b.exact c.exact l r h]

lemma formula
    (L : FiberSeq (M.map (Null f.F).ι) (M.map f.F) (.ofEq (M.null_zero f.exact)))
    (e : g.F ⋙ f.F ≅ g.F ⋙ f.F)
    (he : ∀ x, f.F.map (u.app x) = e.hom.app x)
    (d : i+1=j) (x : ((M.K E).shift 1).H i) :
    L.δ d ((M.loopMap e).H i x) = -(M.map Q.F).H j (shift.HEquiv _ d x) := by
  have h (x) : IsIso (f.F.map (u.app x)) := by rw [he]; exact (e.app x).isIso_hom
  obtain ⟨l,r,t⟩ := arrow_sequence s h
  apply (L.qiso j).1
  rw [L.lift_δ, repeat_boundary M h e he, weight_add M l r t,
    right_weight, comp_H, map_neg]
  rfl

end Boundary
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
