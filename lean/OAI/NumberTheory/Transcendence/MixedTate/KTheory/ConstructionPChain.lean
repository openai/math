module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactBundled
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionDoubling
public import OAI.NumberTheory.Transcendence.Geo.Cx.Subcomplex

/-!
# Chains with prism

Some formalism for chain complexes functorial in probed categories,
with homotopies for natural isomorphisms. Includes the operations

* selecting weight 1 by telescope;
* killing the contribution of the full subcategory of zeros;
* adjoining a formal zero.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open PCat Cx Function

structure PChain extends PCat ⥤ Cx.{0} where
  [rat (C : PCat) : (obj C).Scalar ℚ]
  prism {C D : PCat} (u : Cell C D) : Homotopy (map u.tgt) (map u.src)
  pre {C D E : PCat} (u : Cell C D) (f : E ⟶ C) {i : ℤ} (x : (obj E).E i) :
    (prism (u.pre f)).s i x = (prism u).s i ((map f).f i x)
  post {C D E : PCat} (u : Cell C D) (f : D ⟶ E) {i : ℤ} (x : (obj C).E i) :
    (prism (u.post f)).s i x = (map f).f _ ((prism u).s i x)

attribute [instance] PChain.rat

namespace PChain

variable {C D E : PCat} (P Q R : PChain) {i : ℤ}

lemma H_iso {f g : C ⟶ D} (u : f.F ≅ g.F) (i : ℤ) :
    (P.map f).H i = (P.map g).H i :=
  ((P.prism ⟨f, g, u⟩).H_eq i).symm

lemma qiso {f : C ⟶ D} (h : IsExactEquiv f.F) : (P.map f).Qiso := by
  have := h.equiv
  let g : D ⟶ C := ⟨_, h.inv.exact⟩
  refine SC.qiso_of_inverse _ (P.map g) ?_ ?_
  · intro i
    change (P.map f ≫ P.map g).H i = _
    rw [← P.map_comp, P.H_iso (g := 𝟙 C) f.F.asEquivalence.unitIso.symm, P.map_id, id_H]
  · intro i
    change (P.map g ≫ P.map f).H i = _
    rw [← P.map_comp, P.H_iso (g := 𝟙 D) f.F.asEquivalence.counitIso, P.map_id, id_H]

structure Finitary : Prop where
  inj {C D : PCat} {f : C ⟶ D} (h : Embedding f) (i : ℤ) :
    Injective ((P.map f).f i)
  cover {C : PCat} {I : Type} {B : I → PCat} {f : ∀ j, B j ⟶ C} (h : Wide f)
    {i : ℤ} (x : (P.obj C).E i) :
    ∃ j, x ∈ Set.range ((P.map (f j)).f i)

structure Pointed : Prop where
  zero {C D : PCat} {f : C ⟶ D} (h : ∀ x, IsZero (f.F.obj x)) : P.map f = 0

abbrev nulls (D : PCat) := PCat.sub (C := D) IsZero

def inc (D : PCat) : nulls D ⟶ D := incl IsZero

variable {P Q R}

lemma Pointed.prism_zero (hP : P.Pointed) (u : Cell C D)
    (h : ∀ x, IsZero (u.src.F.obj x)) (i : ℤ) :
    (P.prism u).s i = 0 := by
  let v : Cell C (nulls D) :=
    u.lift IsZero h (fun x => (h x).of_iso (u.iso.app x).symm)
  ext x
  change (P.prism (v.post (inc D))).s i x = 0
  rw [P.post, hP.zero (f := inc D) (fun x => x.property)]
  rfl

structure Map (P Q : PChain) where
  app (C : PCat) : P.obj C ⟶ Q.obj C
  naturality {C D : PCat} (f : C ⟶ D) : P.map f ≫ app D = app C ≫ Q.map f
  comm {C D : PCat} (u : Cell C D) {i : ℤ} (x : (P.obj C).E i) :
    (Q.prism u).s i ((app C).f i x) = (app D).f _ ((P.prism u).s i x)

namespace Map

def id (P : PChain) : Map P P := ⟨fun _ => 𝟙 _, fun _ => rfl, by intros; rfl⟩

def trans (a : Map P Q) (b : Map Q R) : Map P R where
  app C := a.app C ≫ b.app C
  naturality f := by rw [← Category.assoc, a.naturality, Category.assoc, b.naturality, Category.assoc]
  comm _ _ := by simp [b.comm, a.comm]

def nat (a : Map P Q) : P.toFunctor ⟶ Q.toFunctor :=
  ⟨a.app, by intros; apply a.naturality⟩

lemma natural (a : Map P Q) (f : C ⟶ D) (x : (P.obj C).E i) :
    (Q.map f).f i ((a.app C).f i x) = (a.app D).f i ((P.map f).f i x) :=
  (naturality_apply a.nat f x).symm

lemma natural_H (a : Map P Q) (f : C ⟶ D) (x : (P.obj C).H i) :
    (Q.map f).H i ((a.app C).H i x) = (a.app D).H i ((P.map f).H i x) :=
  by simpa using congrArg (fun g => g.H i x) (a.naturality f).symm


def sub (a b : Map P Q) : Map P Q where
  app C := a.app C - b.app C
  naturality f := by simp [a.naturality, b.naturality]
  comm _ _ := by simp [a.comm, b.comm]

def cutMap (n : ℕ) (a b : Map P Q) : Map P Q where
  app C := cut n (a.app C) (b.app C)
  naturality f := by
    ext; simp [cut, map_rat_smul, a.natural, b.natural]
  comm _ _ := by simp [cut, map_rat_smul, a.comm, b.comm]

end Map

variable (P)

/-! ## Shift -/

def prismShift (n : ℤ) (u : Cell C D) :
    Homotopy ((P.map u.tgt).shift n) ((P.map u.src).shift n) where
  s i := sign n • (shift.mk (by omega)).comp (((P.prism u).s (i+n)).comp shift.val)
  s_d _ _ := by ext; simp [Homotopy.s_d]

@[implicit_reducible] def shiftScalar (n : ℤ) (C : PCat) : ((shiftF P.toFunctor n).obj C).Scalar ℚ := by
  change ((P.obj C).shift n).Scalar ℚ
  infer_instance

@[implicit_reducible] def shift (n : ℤ) : PChain where
  toFunctor := shiftF P.toFunctor n
  rat := shiftScalar P n
  prism := P.prismShift n
  pre u f i x := by
    change _ = (P.prismShift n u).s _ (((P.map f).shift _).f _ x)
    simp [prismShift, P.pre]
  post u f i x := by
    change _ = ((P.map f).shift _).f _ _
    apply shift.ext
    simp [prismShift, P.post]

lemma shift_prism (n) (u : Cell C D) (x : ((P.obj C).shift n).E i) :
    ((P.shift n).prism u).s i x =
      sign n • shift.mk (by omega) ((P.prism u).s _ (shift.val x)) := by
  simp only [shift, prismShift, AddMonoidHom.smul_apply]; rfl

lemma Pointed.shift (h : P.Pointed) (n) : (P.shift n).Pointed where
  zero hf := by
    change (P.map _).shift n = 0
    rw [h.zero hf, Hom.shift_zero]

variable {P} in
def Map.shift (a : Map P Q) (n : ℤ) : Map (P.shift n) (Q.shift n) where
  app C := (a.app C).shift n
  naturality f := congrArg (fun g => g.shift n) (a.naturality f)
  comm u i x := by
    dsimp only [PChain.shift, shiftF] at *
    apply Cx.shift.ext
    simp [prismShift, a.comm]

variable {P}

lemma cover_mono {f : C ⟶ E} {g : D ⟶ E} (a : C ⟶ D) (e : a ≫ g = f)
    (x : (P.obj E).E i) :
    x ∈ Set.range ((P.map f).f i) → x ∈ Set.range ((P.map g).f i) := by
  rw [← e, P.map_comp]
  rintro ⟨_, rfl⟩; exact ⟨_, rfl⟩

/-! ## Formal zero -/

@[implicit_reducible] def adjoin (P : PChain) : PChain where
  toFunctor := Adjoin.functor ⋙ P.toFunctor
  rat _ := P.rat _
  prism u := P.prism (Adjoin.cell u)
  pre u f i x :=
    (congrArg (fun v => (P.prism v).s i x) (Adjoin.cell_pre u f)).trans (P.pre ..)
  post u f i x :=
    (congrArg (fun v => (P.prism v).s i x) (Adjoin.cell_post u f)).trans (P.post ..)

def unit (P : PChain) : Map P P.adjoin where
  app C := P.map (Adjoin.unit C)
  naturality f := (P.map_comp ..).symm.trans (P.map_comp (Adjoin.unit _) (Adjoin.functor.map f))
  comm u _ x := (P.pre ..).symm.trans (P.post u (Adjoin.unit _) x)

lemma Pointed.adjoin (h : P.Pointed) : P.adjoin.Pointed where
  zero hf := h.zero (Adjoin.all_zero _ hf)

lemma Finitary.adjoin (h : P.Finitary) : P.adjoin.Finitary where
  inj hf := h.inj (Adjoin.embedding hf)
  cover hf _ x := h.cover (Adjoin.wide hf) x

def Map.adjoin (a : Map P Q) : Map P.adjoin Q.adjoin where
  app _ := a.app _
  naturality _ := a.naturality _
  comm _ _ _ := a.comm ..

/-! ## Reduction -/

namespace Reduce

variable (P)

abbrev nullPart (C : PCat) := (P.map (inc C)).range

instance : (nullPart P C).Stable ℚ := by
  unfold nullPart
  rw [Cx.Hom.range_eq]
  exact Subcomplex.stable_map _ (Cx.Hom.linear_rat _)

abbrev obj (C : PCat) := (nullPart P C).quot

abbrev π (C : PCat) : P.obj C ⟶ obj P C := (nullPart P C).π

lemma mem_null (x : (P.obj C).E i) :
    x ∈ nullPart P C i ↔ (π P C).f i x = 0 :=
  ((nullPart P C).π_eq_zero x).symm

lemma π_surj (i : ℤ) : Surjective ((π P C).f i) := Subcomplex.π_surjective _

lemma nulls (f : C ⟶ D) (h : ∀ x, IsZero (f.F.obj x))
    (x : (P.obj C).E i) : (P.map f).f i x ∈ nullPart P D i :=
  ⟨(P.map (PCat.lift IsZero f h)).f i x,
    congrArg (fun g => g.f i x) (P.map_comp (PCat.lift IsZero f h) (inc D)).symm⟩

lemma mapsTo (f : C ⟶ D) : (P.map f).MapsTo (nullPart P C) (nullPart P D) := by
  rintro i _ ⟨x,rfl⟩
  have := nulls P (inc C ≫ f) (fun y => f.exact.map_zero y.property) x
  rw [P.map_comp] at this; exact this

def map (f : C ⟶ D) : obj P C ⟶ obj P D :=
  (P.map f).mapQuot (mapsTo ..)

lemma map_π (f : C ⟶ D) (x : (P.obj C).E i) :
    (map P f).f i ((π P C).f i x) = (π P D).f i ((P.map f).f i x) := rfl

lemma prism_null (u : Cell C D) (x : (P.obj C).E i) (hx : x ∈ nullPart P C i) :
    (P.prism u).s i x ∈ nullPart P D (i-1) := by
  obtain ⟨x, rfl⟩ := hx
  let v := (u.pre (inc C)).lift IsZero
    (fun z => u.src.exact.map_zero z.property)
    (fun z => u.tgt.exact.map_zero z.property)
  rw [← P.pre]
  exact ⟨_, (P.post v (inc D) x).symm⟩

def s (u : Cell C D) (i : ℤ) : (obj P C).E i →+ (obj P D).E (i-1) :=
  QuotAb.map (P.prism u |>.s i) (prism_null P u)


lemma s_π (u : Cell C D) (x : (P.obj C).E i) :
    s P u i ((π P C).f i x) = (π P D).f _ ((P.prism u).s i x) := rfl

end Reduce

section
open Reduce

@[implicit_reducible] def reduce (P : PChain) : PChain where
  obj := Reduce.obj P
  map := Reduce.map P
  map_id C := by
    ext i x; obtain ⟨x,rfl⟩ := π_surj P i x
    rw [map_π, P.map_id]; rfl
  map_comp f g := by
    ext i x; obtain ⟨x,rfl⟩ := π_surj P i x
    rw [map_π, P.map_comp, comp_f, comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      map_π, map_π]
  rat C := inferInstanceAs ((Reduce.obj P C).Scalar ℚ)
  prism u := {
    s := s P u
    s_d h x := by
      obtain ⟨x,rfl⟩ := π_surj P _ x
      simp only [Cx.Hom.comm, s_π, map_π]
      rw [Homotopy.s_d]
      simp }
  pre u f i x := by
    obtain ⟨x,rfl⟩ := π_surj P i x
    exact congrArg ((π P _).f _) (P.pre u f x)
  post u f i x := by
    obtain ⟨x,rfl⟩ := π_surj P i x
    exact congrArg ((π P _).f _) (P.post u f x)


def reduction (P : PChain) : Map P P.reduce where
  app := π P
  naturality _ := rfl
  comm _ _ _ := rfl

lemma pointed_reduce (P : PChain) : P.reduce.Pointed where
  zero hf := by
    ext i x; obtain ⟨x,rfl⟩ := π_surj P i x
    exact (mem_null ..).mp (Reduce.nulls P _ hf x)

lemma reduction_qiso (hP : P.Finitary)
    (h : (P.obj (PChain.nulls C)).Acyclic) : (P.reduction.app C).Qiso :=
  ((P.map (inc C)).shortExact_range (hP.inj (emb_incl _))).qiso_g_iff.mpr h

end

/-! ## Coproducts -/

section

variable (P)

/-- Countably many copies. -/
abbrev copies (C : PCat) := sum (fun _ : ℕ => P.obj C)

def copiesMap (f : C ⟶ D) : P.copies C ⟶ P.copies D :=
  sum.map (fun _ => P.map f)

def copiesPrism (u : Cell C D) : Homotopy (P.copiesMap u.tgt) (P.copiesMap u.src) :=
  sum.homotopy fun n =>
    ((P.prism u).post (sum.ι (fun _ : ℕ => P.obj D) n)).changeDiff (by simp [copiesMap])

lemma copiesPrism_ι (u : Cell C D) (n : ℕ) (x : (P.obj C).E i) :
    (P.copiesPrism u).s i ((sum.ι _ n).f i x) =
      (sum.ι _ n).f _ ((P.prism u).s i x) := by
  rw [copiesPrism, sum.homotopy_s_ι]; rfl

@[implicit_reducible] def repeatChain : PChain where
  obj := P.copies
  map := P.copiesMap
  map_id _ := by unfold copiesMap; rw [P.map_id]; exact sum.map_id
  map_comp f g := by
    unfold copiesMap; rw [P.map_comp]
    exact sum.map_comp (fun _ => P.map g) (fun _ => P.map f)
  rat C := inferInstanceAs ((P.copies C).Scalar ℚ)
  prism := P.copiesPrism
  pre u f i x := by
    induction x using sum.induction with
    | zero => simp
    | add _ _ h k => simp only [map_add, h, k]
    | incl => simp [copiesPrism_ι, copiesMap, P.pre]
  post u f i x := by
    induction x using sum.induction with
    | zero => simp
    | add _ _ h k => simp only [map_add, h, k]
    | incl =>
      simp [copiesPrism_ι, copiesMap, P.post]

def includeCopy (n : ℕ) : Map P P.repeatChain where
  app C := sum.ι (fun _ => P.obj C) n
  naturality f := (sum.map_ι (a := n) (fun _ => P.map f)).symm
  comm _ _ _ := copiesPrism_ι ..

variable {P}

def desc (a : ℕ → Map P Q) : Map P.repeatChain Q where
  app C := sum.desc fun n => (a n).app C
  naturality f := by
    refine sum.hom_ext fun n => ?_
    dsimp only [repeatChain, copiesMap]
    ext i x
    simp [Map.natural]
  comm u i x := by
    dsimp only [repeatChain] at *
    induction x using sum.induction with
    | zero => simp
    | add _ _ h k => simp only [map_add, h, k]
    | incl => simp [copiesPrism_ι, Map.comm]

lemma cover_add {I : Type} {B : I → PCat} {f : ∀ j, B j ⟶ C} (h : Wide f)
    {x y : (P.obj C).E i}
    (hx : ∃ j, x ∈ Set.range ((P.map (f j)).f i))
    (hy : ∃ j, y ∈ Set.range ((P.map (f j)).f i)) :
    ∃ j, x+y ∈ Set.range ((P.map (f j)).f i) := by
  obtain ⟨j, ⟨u,rfl⟩, ⟨v,rfl⟩⟩ := h.combine _ _
    (fun a e => cover_mono a e x) (fun a e => cover_mono a e y) hx hy
  exact ⟨j,u+v,map_add ..⟩

lemma Finitary.repeatChain (h : P.Finitary) : P.repeatChain.Finitary where
  inj hf i _ _ e :=
    sum.ext fun n => h.inj hf i (congrArg ((sum.π _ n).f i) e)
  cover hf i x := by
    induction x using sum.induction with
    | zero => exact ⟨hf.nonempty.some, 0, map_zero _⟩
    | add _ _ hx hy => exact cover_add hf hx hy
    | incl n x =>
      obtain ⟨j,x,rfl⟩ := h.cover hf x
      exact ⟨j, _, (P.includeCopy n).natural _ x⟩

end

/-! ## Cone -/

namespace Map

variable (a : Map P Q)

/-- Prism operator: on second coordinates the usual shift sign. -/
def coneS (u : Cell C D) (i : ℤ) : (cone (a.app C)).E i →+ (cone (a.app D)).E (i-1) where
  toFun x := cone.mk
    ((Q.prism u).s i (cone.fst x))
    (- (P.obj D).reindex (by omega) ((P.prism u).s _ (cone.snd x)))
  map_zero' := by ext <;> simp
  map_add' _ _ := by
    ext <;> simp only [cone.fst_mk, cone.snd_mk, map_add]
    exact neg_add ..

lemma coneS_apply (u : Cell C D) (x : (cone (a.app C)).E i) :
    a.coneS u i x =
      cone.mk ((Q.prism u).s i (cone.fst x))
        (- (P.obj D).reindex (by omega) ((P.prism u).s _ (cone.snd x))) := rfl

def conePrism (u : Cell C D) :
    Homotopy
      (cone.map (P.map u.tgt) (Q.map u.tgt) (a.naturality _))
      (cone.map (P.map u.src) (Q.map u.src) (a.naturality _)) where
  s := a.coneS u
  s_d _ _ := by
    ext <;> simp [coneS_apply, Homotopy.s_d, a.comm]
    rw [← sub_sub, sub_neg_eq_add]


attribute [local instance] factLinearRat

@[implicit_reducible] def coneChain : PChain where
  obj C := cone (a.app C)
  map f := cone.map _ _ (a.naturality f)
  map_id C := (coneF a.nat).map_id C
  map_comp f g := (coneF a.nat).map_comp f g
  rat C := inferInstanceAs ((cone (a.app C)).Scalar ℚ)
  prism := a.conePrism
  pre u f i x := by
    dsimp only [conePrism]
    ext <;> simp [coneS_apply, pre]
  post u f i x := by
    dsimp only [conePrism]
    ext <;> simp [coneS_apply, post]

def intoCone : Map Q a.coneChain where
  app _ := cone.ι _
  naturality f := (cone.map_ι _ _ (a.naturality f)).symm
  comm u i x := by
    dsimp only [coneChain, conePrism]
    ext <;> simp [coneS_apply]


lemma coneChain_finitary (h : P.Finitary) (k : Q.Finitary) :
    a.coneChain.Finitary where
  inj hf i x y e :=
    cone.ext (k.inj hf i (congrArg cone.fst e)) (h.inj hf _ (congrArg cone.snd e))
  cover hf i x := by
    obtain ⟨j, ⟨y,hy⟩, ⟨z,hz⟩⟩ := hf.combine _ _
      (fun b e => cover_mono b e (cone.fst x)) (fun b e => cover_mono b e (cone.snd x))
      (k.cover hf _) (h.cover hf _)
    exact ⟨j, cone.mk y z, cone.ext hy hz⟩

end Map

/-! ## Weight-one construction -/

variable (P)

@[implicit_reducible] def twice : PChain where
  toFunctor := Twice.functor ⋙ P.toFunctor
  rat _ := P.rat _
  prism u := P.prism (Twice.cell u)
  pre u f _ x := P.pre (Twice.cell u) (Twice.functor.map f) x
  post u f _ x := P.post (Twice.cell u) (Twice.functor.map f) x

def left : Map P.twice P where
  app C := P.map (Twice.left C)
  naturality f := (P.map_comp (Twice.functor.map f) _).symm.trans (P.map_comp (Twice.left _) f)
  comm u _ x := (P.pre u (Twice.left _) x).symm.trans (P.post (Twice.cell u) (Twice.left _) x)


def right : Map P.twice P where
  app C := P.map (Twice.right C)
  naturality f := by
    change P.map (Twice.functor.map f) ≫ _ = _
    rw [← P.map_comp, Twice.map_right, P.map_comp]
  comm u _ x := by
    refine (P.pre u (Twice.right _) x).symm.trans ?_
    rw [← Twice.cell_right, P.post]; rfl

variable {P} in
lemma Finitary.twice (h : P.Finitary) : P.twice.Finitary where
  inj hf := h.inj (Twice.embedding hf)
  cover hf _ x := h.cover (Twice.wide hf) x

/-- Telescope differential, where the transition span is
left ⟵ twice ⟶ cut (double, left). -/
def delta : Map P.twice.repeatChain P.repeatChain :=
  desc fun n => Map.sub
    (P.left.trans (P.includeCopy n))
    ((Map.cutMap (schedule n) P.right P.left).trans (P.includeCopy (n+1)))

@[implicit_reducible]
def select : PChain := P.delta.coneChain

def η : Map P P.select := (P.includeCopy 0).trans P.delta.intoCone

variable {P} in
lemma Finitary.select (h : P.Finitary) : P.select.Finitary :=
  P.delta.coneChain_finitary h.twice.repeatChain h.repeatChain

section

variable [HasBinaryBiproducts C]

def double (C : PCat) [HasBinaryBiproducts C] : C ⟶ C :=
  Twice.choose C ≫ Twice.right C

lemma double_fun : (double C).F = stdSum (𝟭 C) (𝟭 C) := rfl

abbrev twiceRel : sum (fun _ : ℕ => P.obj C) ⟶ sum (fun _ : ℕ => P.twice.obj C) :=
  sum.map (fun _ => P.map (Twice.choose C))


lemma qiso_twiceRel : (P.twiceRel (C := C)).Qiso := by
  refine sum.qiso_map _ fun _ => (P.qiso Twice.equiv_left).cancel_left ?_
  change (P.map (Twice.choose C) ≫ P.map (Twice.left _)).Qiso
  rw [← P.map_comp, Twice.choose_left, P.map_id]
  exact Cx.Hom.qiso_id

omit [HasBinaryBiproducts C] in
lemma delta_copy (n : ℕ) (x : (P.obj (Twice.functor.obj C)).E i) :
    (P.delta.app C).f i ((sum.ι (fun _ : ℕ => P.obj (Twice.functor.obj C)) n).f i x) =
      (sum.ι (fun _ => P.obj C) n).f i ((P.map (Twice.left C)).f i x) -
      (sum.ι (fun _ => P.obj C) (n+1)).f i
        (cut (schedule n) ((P.map (Twice.right C)).f i x) ((P.map (Twice.left C)).f i x)) := by
  dsimp only [delta, desc]
  erw [sum.desc_ι_f]
  rfl

lemma delta_twiceRel :
    (P.delta.app C).comp P.twiceRel =
      (Cx.Hom.id _).comp (tel.delta (X := fun _ => P.obj C)
        (Selector.trans (P.map (double C)))) := by
  refine sum.hom_ext fun n => ?_
  apply Cx.Hom.ext
  intro i x
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply, twiceRel]
  erw [sum.map_ι_f, delta_copy, tel.delta_ι_f]
  have e (a : Twice.functor.obj C ⟶ C) :
      (P.map a).f i ((P.map (Twice.choose C)).f i x) =
        (P.map (Twice.choose C ≫ a)).f i x := by rw [P.map_comp]; rfl
  erw [e, e, Twice.choose_left, P.map_id]
  rfl

def compare : Selector.output (P.map (double C)) ⟶ P.select.obj C :=
  cone.map _ _ (delta_twiceRel P)

lemma compare_qiso : (P.compare (C := C)).Qiso :=
  cone.qiso_map (delta_twiceRel P) (P.qiso_twiceRel) Cx.Hom.qiso_id

lemma compare_ι :
    Selector.ι (P.map (double C)) 0 ≫ P.compare = P.η.app C := by
  apply Cx.Hom.ext
  intro i x
  apply cone.ext
  · rfl
  · exact map_zero (P.twiceRel.f _)

lemma selects (h : ∀ x, InWeights ((P.map (double C)).H i) Set.univ x) :
    Selects ((P.map (double C)).H i) ((P.η.app C).H i) := by
  rw [← P.compare_ι, comp_H]
  exact (Selector.selects _ h).post _ (P.compare_qiso i)

end

lemma select_acyclic (h : ∀ x : C, IsZero x) : (P.select.obj C).Acyclic := by
  have : HasBinaryBiproducts C :=
    ⟨fun x y => (BiprodData.ofIsZero x (h y)).hasBinaryBiproduct⟩
  let e : (double C).F ≅ PCat.Hom.F (𝟙 C) :=
    NatIso.ofComponents (fun _ => (h _).iso (h _)) (fun _ => (h _).eq_of_src ..)
  intro i
  have eigen (x : (P.obj C).H i) : (P.map (double C)).H i x = (2:ℚ)^0 • x := by
    rw [P.H_iso e, P.map_id, id_H, pow_zero, one_smul]; rfl
  have s := P.selects (fun x => .eigen (Set.mem_univ 0) (eigen x))
  have hz (x : (P.select.obj C).H i) : x = 0 := by
    obtain ⟨x,rfl⟩ := s.surj x
    exact (s.kernel x).mpr (.eigen (show 0 ≠ (1:ℕ) by decide) (eigen x))
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma select_reduction_qiso (h : P.Finitary) :
    (P.select.reduction.app C).Qiso :=
  reduction_qiso h.select (P.select_acyclic (fun x => zero_full_iff.mpr x.property))

/-! ## Continuity -/

variable {P}

lemma Finitary.shift (h : P.Finitary) (n) : (P.shift n).Finitary where
  inj hf i := h.inj hf (i+n)
  cover hf _ x := h.cover hf (Cx.shift.val x)

variable {I : Type} (S : I → ObjectProperty C)
  (dir : Directed (· ≤ ·) S)
  (cover : ∀ x, ∃ j, S j x)
include dir cover

lemma Finitary.union_surj [Nonempty I] (h : P.Finitary) (x : (P.obj C).H i) :
    ∃ j y, (P.map (incl (S j))).H i y = x := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  obtain ⟨j,y,rfl⟩ := h.cover (wide_incl S dir cover) x
  refine ⟨j, _, (P.map _).H_cl (x := y) ?_⟩
  exact h.inj (emb_incl _) _ (by rw [map_zero, ← Cx.Hom.comm]; exact hx)

lemma Finitary.union_zero (h : P.Finitary) {j : I} (x : (P.obj (sub (S j))).H i)
    (hx : (P.map (incl (S j))).H i x = 0) :
    ∃ k, ∃ le : S j ≤ S k, (P.map (ofLE le)).H i x = 0 := by
  have : Nonempty I := ⟨j⟩
  obtain ⟨x,z,rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ z] at hx
  obtain ⟨y,hy⟩ := (cl_eq_zero (z.map _)).mp hx
  obtain ⟨k,yk⟩ := h.cover (wide_incl S dir cover) y
  obtain ⟨l,u,v⟩ := dir j k
  obtain ⟨y,rfl⟩ := cover_mono (ofLE v) (ofLE_incl v) y yk
  refine ⟨l,u,?_⟩
  rw [Cx.Hom.H_cl _ z, cl_eq_zero (z.map _)]
  refine ⟨y, h.inj (emb_incl (S l)) i ?_⟩
  rw [← Cx.Hom.comm, hy, ← ofLE_incl u, P.map_comp]; rfl

variable (a : Map P Q) (h : P.Finitary) (q : ∀ D, (a.app D).Qiso)
include h q

lemma union_surj [Nonempty I] (x : (Q.obj C).H i) :
    ∃ j y, (Q.map (incl (S j))).H i y = x := by
  obtain ⟨x,rfl⟩ := (q C i).2 x
  obtain ⟨j,y,rfl⟩ := h.union_surj S dir cover x
  exact ⟨j, _, a.natural_H _ y⟩

lemma union_zero {j : I} (x : (Q.obj (sub (S j))).H i)
    (hx : (Q.map (incl (S j))).H i x = 0) :
    ∃ k, ∃ le : S j ≤ S k, (Q.map (ofLE le)).H i x = 0 := by
  obtain ⟨x,rfl⟩ := (q _ i).2 x
  rw [a.natural_H] at hx
  obtain ⟨k,l,w⟩ := h.union_zero S dir cover x ((q C i).1 (by rw [map_zero,hx]))
  exact ⟨k,l, by rw [a.natural_H,w,map_zero]⟩

end PChain
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
