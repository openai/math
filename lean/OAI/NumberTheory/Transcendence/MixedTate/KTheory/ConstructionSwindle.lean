module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionAdditivity
import OAI.NumberTheory.Transcendence.Geo.Simplicial.Rowwise

/-!
# Swindle for split extensions

If a map out of homology of the core satisfies the biproduct relations,
it satisfies the SES relation whenever there are pointwise splittings.
These need not be functorial. This will be used in the spectral-sequence
analysis of the split case, both on our exact category and on flag categories.

The trick is the following. Take the SES X → Y → Z parametrized by a
groupoid J. Enlarge J to vary an arrow T → Z. Consider the defect of the
desired relation on the pullback SES along this arrow. Substitution

* R: T ↦ X ⊕ T

preserves the defect by additivity, while substitution

* L: T ↦ Y ×_Z T

kills the defect by additivity. But L,R are isomorphic locally over J
(where we have splittings), so id + L - R is invertible on homology,
by an argument with a Čech resolution. Thus defect = 0.
-/

noncomputable section

open CategoryTheory Simplicial Opposite Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

namespace Swindle
open Cx SC

variable {I : Type} [SmallCategory I] (P : I ⥤ Type)

structure Framed (a : ℕ) where
  i : I
  frame : Fin (a+1) → P.obj i

instance (a : ℕ) : SmallCategory (Framed P a) where
  Hom x y := { f : x.i ⟶ y.i // ∀ k, P.map f (x.frame k) = y.frame k }
  id x := ⟨𝟙 x.i, by simp⟩
  comp f g := ⟨f.val ≫ g.val, fun k => by simp [f.property, g.property]⟩

def forgetF (a : ℕ) : Framed P a ⥤ I where
  obj := Framed.i
  map f := f.val

def res {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋b⦌) : Framed P b ⥤ Framed P a where
  obj x := ⟨x.i, fun k => x.frame (α k)⟩
  map f := ⟨f.val, fun _ => f.property _⟩

def cover : Bi (Type) where
  obj z := (nerve (Framed P z.1.unop.len)).obj z.2
  map f := ↾fun x => f.2.unop.toOrderHom.monotone.functor ⋙ x ⋙ res P f.1.unop
  map_id _ := rfl
  map_comp _ _ := rfl

def forgetC : (cover P).swap ⟶ Bi.left (nerve I) where
  app _ := ↾fun x => x ⋙ forgetF P _
  naturality _ _ _ := rfl

def forgetD : (cover P).diag ⟶ nerve I := Bi.diagTo (Z := (cover P).swap) (forgetC P)

def Tuples (T : Type) : SSet where
  obj z := Fin (z.unop.len+1) → T
  map f := ↾fun x k => x (f.unop k)
  map_id _ := rfl
  map_comp _ _ := rfl


lemma tuples_qiso {T : Type} (t : T) : (aug ℚ (Tuples T)).Qiso := by
  let p : Product (Tuples (Fin 2)) (Tuples T) (Tuples T) :=
    ⟨fun v x k => if v k = 1 then t else x k, fun _ _ _ => rfl⟩
  refine aug_qiso ℚ (fun _ => t) ?_
  intro i
  rw [← Hom.id_H, ← chainMap_id]
  exact (p.prism ℚ (fun k => k)).H_eq i

variable {b : ℕ}

abbrev Sections (x : nerve I _⦋b⦌) := ↥(x ⋙ P).sections

def pack (x : nerve I _⦋b⦌) : Tuples (Sections P x) ⟶ (cover P).swap.row b where
  app _ := ↾fun t => {
    obj j := ⟨x.obj j, fun k => (t k).val j⟩
    map f := ⟨x.map f, fun k => (t k).property f⟩
    map_id j := Subtype.ext (x.map_id j)
    map_comp f g := Subtype.ext (x.map_comp f g)
  }
  naturality _ _ _ := rfl


lemma forget_qiso (h : ∀ i, Nonempty (P.obj i)) :
    (chainMap ℚ (forgetD P)).Qiso := by
  refine Bi.diag_chain_qiso ℚ (forgetC P) fun b =>
    Bi.rowTo_qiso ℚ (forgetC P) b (pack P) ?_ (fun _ _ _ => rfl) ?_
  · intro n
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun x => ⟨x ⋙ forgetF P n, fun k =>
        ⟨fun j => (x.obj j).frame k, fun f => (x.map f).property k⟩⟩, fun _ => rfl, fun _ => rfl⟩
  · intro x
    obtain ⟨t⟩ := h (x.obj 0)
    refine tuples_qiso ⟨fun j => (x ⋙ P).map (homOfLE (Fin.zero_le j)) t, ?_⟩
    intro j k f
    rw [← Functor.map_comp_apply]
    rfl

structure Action where
  F : I ⥤ I
  act : P ⟶ F ⋙ P

def actF (L : Action P) (a : ℕ) : Framed P a ⥤ Framed P a where
  obj x := ⟨L.F.obj x.i, fun k => L.act.app _ (x.frame k)⟩
  map f := ⟨L.F.map f.val, fun k => by
    dsimp only
    rw [← f.property k]
    exact ConcreteCategory.congr_hom (L.act.naturality f.val).symm _⟩
  map_id _ := Subtype.ext (L.F.map_id _)
  map_comp f g := Subtype.ext (L.F.map_comp _ _)

def actC (L : Action P) : cover P ⟶ cover P where
  app _ := ↾fun x => x ⋙ actF P L _
  naturality _ _ _ := rfl


lemma simp_combo {X : SimplicialObject AddCommGrpCat.{0}} (f g : X ⟶ X) :
    simpMap (𝟙 _ + (f-g)) = Hom.id _ + (simpMap f - simpMap g) := by
  change simpFunctor.map _ = _
  rw [Functor.map_add, Functor.map_sub, simpFunctor.map_id]
  rfl

lemma diag_combo {X : Bi AddCommGrpCat.{0}} (f g : X ⟶ X)
    (h : ∀ a i, (simpMap (Bi.rowMap f a)).H i = (simpMap (Bi.rowMap g a)).H i) :
    (Hom.id _ + (Bi.dmap f - Bi.dmap g)).Qiso := by
  rw [show _ + (Bi.dmap f - Bi.dmap g) = Bi.dmap (𝟙 X + (f-g)) from
    (simp_combo (Bi.diagMap f) (Bi.diagMap g)).symm]
  apply Bi.diag_qiso
  intro a i
  change Function.Bijective ((simpMap (𝟙 _ + (Bi.rowMap f a - Bi.rowMap g a))).H i)
  rw [simp_combo, Hom.add_H, Hom.id_H, Hom.sub_H, h, sub_self, add_zero]
  exact Function.bijective_id

lemma act_surj (h : ∀ i, Nonempty (P.obj i))
    (L R : Action P)
    (loc : ∀ a, Nonempty (actF P L a ⟶ actF P R a)) (i : ℤ) :
    Function.Surjective fun x => x + ((barMap L.F).H i x - (barMap R.F).H i x) := by
  let d (M : Action P) := chainMap ℚ (Bi.diagMap (actC P M))
  have hq : (Hom.id _ + (d L - d R)).Qiso :=
    diag_combo (Bi.linearizeMap ℚ (actC P L)) (Bi.linearizeMap ℚ (actC P R))
      fun a j => barMap_H_nat (loc a).some j
  let v : chain ℚ (cover P).diag ⟶ₖ bar I := chainMap ℚ (forgetD P)
  have hv : v.Qiso := forget_qiso P h
  intro x
  obtain ⟨y, rfl⟩ := (hv i).surjective x
  obtain ⟨z, rfl⟩ := (hq i).surjective y
  have step (M : Action P) :
      (barMap M.F).H i (v.H i z) = v.H i ((d M).H i z) := by
    have e : (barMap M.F).comp v = v.comp (d M) :=
      (chainMap_comp ..).symm.trans
        (chainMap_comp ℚ (Bi.diagMap (actC P M)) (forgetD P))
    replace e := congrArg (fun m => m.H i) e
    rw [Hom.comp_H, Hom.comp_H] at e
    exact DFunLike.congr_fun e z
  use v.H i z
  dsimp only
  rw [step, step, Hom.add_H, Hom.sub_H, Hom.id_H]
  simp

variable {J C : Type} [Groupoid.{0} J] [SmallCategory C] (Z : J ⥤ C)

abbrev Base := Comma (Core.inclusion C) Z

def t : Base Z ⥤ C := Comma.fst _ _ ⋙ Core.inclusion C

def p : Base Z ⥤ J := Comma.snd _ _

def arrow : t Z ⟶ p Z ⋙ Z := Comma.natTrans _ _


local instance : Groupoid.{0} (Base Z) :=
  Groupoid.ofIsIso (C := Base Z) (fun {x y} f =>
    (Comma.isoMk (X := x) (Y := y) (asIso f.left) (asIso f.right) f.w).isIso_hom)

variable {A : Type} [Groupoid.{0} A] {Z}

def lift (U : A ⥤ J) {M : A ⥤ C} (ar : M ⟶ U ⋙ Z) : A ⥤ Base Z where
  obj a := ⟨⟨M.obj a⟩, U.obj a, ar.app a⟩
  map f := ⟨(Core.functorToCore M).map f, U.map f, ar.naturality f⟩
  map_id a := Comma.hom_ext _ _ (Core.hom_ext (M.map_id a)) (U.map_id a)
  map_comp f g := Comma.hom_ext _ _ (Core.hom_ext (M.map_comp f g)) (U.map_comp f g)

variable (S : J ⥤ Type)

abbrev Fiber (Z : J ⥤ C) := p Z ⋙ S

def go {M : Base Z ⥤ C} (ar : M ⟶ p Z ⋙ Z) : Action (Fiber S Z) :=
  ⟨lift (p Z) ar, 𝟙 _⟩

open CategoryTheory.Functor (whiskerLeft whiskeringLeft)

lemma local_go {M N : Base Z ⥤ C} (l : M ⟶ p Z ⋙ Z) (r : N ⟶ p Z ⋙ Z) (a : ℕ)
    (e : forgetF (Fiber S Z) a ⋙ M ≅ forgetF (Fiber S Z) a ⋙ N)
    (h : e.hom ≫ whiskerLeft _ r = whiskerLeft _ l) :
    Nonempty (actF _ (go S l) a ⟶ actF _ (go S r) a) := by
  refine ⟨⟨fun x => ⟨⟨⟨e.app x⟩, 𝟙 (p Z |>.obj x.i), ?_⟩, ?_⟩, ?_⟩⟩
  · change (e.hom ≫ whiskerLeft _ r).app x = l.app x.i ≫ Z.map (𝟙 _)
    rw [h, Z.map_id]; exact (Category.comp_id (l.app x.i)).symm
  · exact fun k => ConcreteCategory.congr_hom (S.map_id _) (x.frame k)
  · intro x y f
    exact Subtype.ext (Comma.hom_ext _ _
      (Core.hom_ext (e.hom.naturality f))
      ((Category.comp_id ((p Z).map f.val)).trans (Category.id_comp _).symm))

variable {Y : J ⥤ C}

def splittings (v : Y ⟶ Z) : J ⥤ Type where
  obj j := {r // r ≫ v.app j = 𝟙 _}
  map g := ↾fun r => ⟨inv (Z.map g) ≫ r.val ≫ Y.map g,
    by simp [reassoc_of% r.property]⟩
  map_id j := by
    ext r
    simp
  map_comp g f := by
    ext r
    simp

lemma free_split (v : Y ⟶ Z) (a : ℕ) :
    let G := forgetF (Fiber (splittings v) Z) a ⋙ p Z
    ∃ r, r ≫ whiskerLeft G v = 𝟙 _ := by
  intro G
  refine ⟨⟨fun x => (x.frame 0).val, ?_⟩, NatTrans.ext (funext fun x => (x.frame 0).property)⟩
  intro x y f
  exact (IsIso.eq_inv_comp (Z.map (G.map f))).mp
    (congrArg Subtype.val (f.property 0).symm)


section
variable {D : Type} [SmallCategory D] [Preadditive D] [Probes D] [IsExact D]
  {X W U T M N : D} {u : X ⟶ W} {v : W ⟶ U} {f : T ⟶ U} {g : M ⟶ W} {h : M ⟶ T}

-- Pull along something that already lifts
lemma along_lift (s : SES u v) (q : ExactSq g h v f)
    (l : T ⟶ W) (e : l ≫ v = f) :
    ∃ b : BiprodData X T M, b.snd = h := by
  obtain ⟨_, -, r⟩ := q.flip.ker s
  obtain ⟨j, -, k⟩ := q.lift (e.trans (Category.id_comp _).symm)
  obtain ⟨b, -, hb, -⟩ := r.split j k
  exact ⟨b, hb⟩

omit [IsExact D] in
lemma along_id (q : ExactSq g h v f) [hf : IsIso f] : IsIso g :=
  isIso_of_probe (q.mono_iff.mpr (.of_iso _)) (q.epi_iff.mpr (.of_iso _))


lemma along_sum (q : ExactSq g h v f) (b : BiprodData X T N)
    {K : D} {g' : K ⟶ W} {h' : K ⟶ N} (q' : ExactSq g' h' v (b.snd ≫ f)) :
    Nonempty (BiprodData X M K) := by
  obtain ⟨a, ag, ah⟩ := q.lift (v := h' ≫ b.snd) (q'.comm.trans (Category.assoc ..).symm)
  obtain ⟨i, ig, ih⟩ := q'.lift (u := 0) (v := b.inl) (by simp)
  obtain ⟨j, jg, jh⟩ := q'.lift (u := g) (v := h ≫ b.inr) (by simp [q.comm])
  refine ⟨⟨i, j, h' ≫ b.fst, a, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, ih, b.inl_fst]
  · apply q.ext_to <;> simp [ag, ah, ig, reassoc_of% ih]
  · simp [reassoc_of% jh]
  · apply q.ext_to <;> simp [ag, ah, jg, reassoc_of% jh]
  · apply q'.ext_to
    · simp [ig, jg, ag]
    · simp [ih, jh, reassoc_of% ah, ← Preadditive.comp_add, b.total]

end

variable [Preadditive C] [Probes C] [IsExact C]
    {X : J ⥤ C} {u : X ⟶ Y} {v : Y ⟶ Z}
    {M N : Base Z ⥤ C} {g : M ⟶ p Z ⋙ Y} {h : M ⟶ t Z}

lemma local_pull (s : SES u v) (q : ExactSq g h (whiskerLeft _ v) (arrow Z))
    (b : BiprodData (p Z ⋙ X) (t Z) N) (a : ℕ) :
    Nonempty (actF _ (go (splittings v) (h ≫ arrow Z)) a ⟶
              actF _ (go (splittings v) (b.snd ≫ arrow Z)) a) := by
  let F := forgetF (Fiber (splittings v) Z) a
  let pull := (whiskeringLeft _ _ C).obj F
  have hp : IsExactFn pull := .before F
  have sv : SES (whiskerLeft (p Z) u) (whiskerLeft _ v) :=
    (IsExactFn.before (p Z)).map s
  obtain ⟨r, hr⟩ : ∃ r, r ≫ pull.map (whiskerLeft (p Z) v) = 𝟙 _ := free_split v a
  obtain ⟨c, hc⟩ := along_lift (hp.map sv) (q.map hp)
    (pull.map (arrow Z) ≫ r) (by rw [Category.assoc, hr, Category.comp_id])
  refine local_go _ _ _ _ (c.iso (b.push pull)) ?_
  change (c.iso (b.push pull)).hom ≫ pull.map (b.snd ≫ _) = pull.map (h ≫ _)
  rw [pull.map_comp, ← Category.assoc, pull.map_comp]
  rw [show pull.map b.snd = (b.push pull).snd from rfl]
  simp [hc]

lemma lift_pull (q : ExactSq g h (whiskerLeft _ v) (arrow Z))
    (U : A ⥤ J) {T : A ⥤ C} (ar : T ⟶ U ⋙ Z) :
    ExactSq (whiskerLeft (lift U ar) g) (whiskerLeft (lift U ar) h)
      (whiskerLeft U v) ar :=
  q.map (.before (lift U ar))

variable {i : ℤ} {V : Type} [AddCommGroup V] (f : (bar (Core C)).H i →+ V)

def value (T : A ⥤ C) : (bar A).H i →+ V :=
  f.comp ((barMap (Core.functorToCore T)).H i)

omit [Preadditive C] [Probes C] [IsExact C] in
lemma value_pre (T : A ⥤ C) (U : J ⥤ A) (x : (bar J).H i) :
    value f T ((barMap U).H i x) = value f (U ⋙ T) x := by
  rw [value, value, TraceK.toCore_left, barMap_comp, Hom.comp_H]
  rfl

omit [Preadditive C] [Probes C] [IsExact C] in
lemma value_iso {T T' : A ⥤ C} (e : T ≅ T') : value f T = value f T' := by
  rw [value, value, barMap_H_nat (TraceK.toCoreHom e)]

lemma base_step (hf : IsAdditive f) (s : SES u v)
    (sp : ∀ j, ∃ r, r ≫ v.app j = 𝟙 _)
    (q : ExactSq g h (whiskerLeft _ v) (arrow Z))
    (b : BiprodData (p Z ⋙ X) (t Z) N)
    (x : (bar (Base Z)).H i) :
    value f M x = value f (p Z ⋙ X) x + value f (t Z) x := by
  let L := go (splittings v) (h ≫ arrow Z)
  let R := go (splittings v) (b.snd ≫ arrow Z)
  have ne (x) : Nonempty ((Fiber (splittings v) Z).obj x) :=
    ⟨⟨_, (sp ((p Z).obj x)).choose_spec⟩⟩
  obtain ⟨z, hz⟩ := act_surj _ ne L R (local_pull s q b) i x
  rw [← hz]
  simp only [map_add, map_sub, value_pre]
  have l : value f (L.F ⋙ M) z = value f (p Z ⋙ X) z + value f M z := by
    have sv : SES (whiskerLeft (p Z) u) (whiskerLeft _ v) :=
      (IsExactFn.before (p Z)).map s
    obtain ⟨b', -⟩ := along_lift sv (lift_pull q (p Z) (h ≫ arrow Z)) g q.comm
    exact hf b' z
  have r : value f (R.F ⋙ M) z = value f (p Z ⋙ X) z + value f M z :=
    hf (along_sum q b (lift_pull q (p Z) (b.snd ≫ arrow Z))).some z
  rw [l, r, sub_self]
  rw [show L.F ⋙ p Z ⋙ X = R.F ⋙ p Z ⋙ X from rfl, sub_self, add_zero, add_zero]
  rw [show L.F ⋙ t Z = M from rfl, show R.F ⋙ t Z = N from rfl]
  rw [show value f N z = value f (p Z ⋙ X) z + value f (t Z) z from hf b z]
  abel

lemma finish (hf : IsAdditive f) (s : SES u v)
    (sp : ∀ j, ∃ r, r ≫ v.app j = 𝟙 _) (x : (bar J).H i) :
    value f Y x = value f X x + value f Z x := by
  have sv : SES (whiskerLeft (p Z) u) (whiskerLeft _ v) :=
    (IsExactFn.before (p Z)).map s
  obtain ⟨M, g, h, q⟩ := sv.adEpi.pull (arrow Z)
  let ar : Z ⟶ 𝟭 J ⋙ Z := 𝟙 _
  let u := lift (𝟭 J) ar
  have e : IsIso ar := inferInstanceAs (IsIso (𝟙 Z))
  have : IsIso (whiskerLeft u g) := along_id (lift_pull q (𝟭 J) ar) (hf := e)
  have r := base_step f hf s sp q (.std _ _) ((barMap u).H i x)
  rw [value_pre, value_pre, value_pre, value_iso f (asIso (whiskerLeft u g))] at r
  exact r

end Swindle

open SC
variable {C J : Type} [SmallCategory C] [Preadditive C] [Probes C] [IsExact C]
  [Groupoid.{0} J] {V : Type} [AddCommGroup V] {i : ℤ}
  {f : (bar (Core C)).H i →+ V}

public theorem IsAdditive.ses (hf : IsAdditive f)
    {X Y Z : J ⥤ C} {u : X ⟶ Y} {v : Y ⟶ Z} (s : SES u v)
    (sp : ∀ j, ∃ r, r ≫ v.app j = 𝟙 _) (x : (bar J).H i) :
    f ((barMap (Core.functorToCore Y)).H i x) =
      f ((barMap (Core.functorToCore X)).H i x) + f ((barMap (Core.functorToCore Z)).H i x) :=
  Swindle.finish f hf s sp x

end OAI.NumberTheory.Transcendence.MixedTate.KTheory

/-! ## Peeling a flag

In the split case, split off the last step of a flag. It follows that
an additive map on flag homology which vanishes on degeneracies must
vanish in lengths strictly above one.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction.Peel
open Slot Flags
open SimplexCategory (δ σ)

variable {C : PCat} (n : ℕ)

def lo : ⦋n+1⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => min i (Fin.last n).castSucc,
    fun _ _ h => min_le_min_right _ h⟩

def hi : ⦋n+1⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => max i (Fin.last n).castSucc,
    fun _ _ h => max_le_max_right _ h⟩


abbrev pen : V ⦋n+1⦌ := (Fin.last n).castSucc

lemma lo_eq (i) : (lo n).toOrderHom i = min i (pen n) := rfl
lemma hi_eq (i) : (hi n).toOrderHom i = max i (pen n) := rfl

lemma pen_lt : pen n < Fin.last _ := Fin.castSucc_lt_last _

lemma lo_deg : ¬ Mono (lo n) := by
  intro h
  apply (pen_lt n).ne
  apply SimplexCategory.mono_iff_injective.mp h
  rw [lo_eq, lo_eq, min_self, min_eq_right (pen_lt n).le]

lemma hi_deg (hn : n > 0) : ¬ Mono (hi n) := by
  intro h
  have k : 0 < pen n := hn
  apply k.ne
  apply SimplexCategory.mono_iff_injective.mp h
  rw [hi_eq, hi_eq, max_self, max_eq_right k.le]

variable {n}

lemma map_lo (i) : map (lo n) (head i) = head (min i (pen n)) :=
  Slot.ext (min_eq_left (Fin.zero_le _)) rfl

lemma map_hi_zero {i} (h : i ≤ pen n) :
    map (hi n) (head i) = diag (pen n) :=
  Slot.ext (max_eq_right (Fin.zero_le _)) (max_eq_right h)

lemma map_hi_total : map (hi n) (total _) = tail (pen n) :=
  Slot.ext (max_eq_right (Fin.zero_le _)) (max_eq_left (pen_lt n).le)


lemma pen_or_last (i : V ⦋n+1⦌) : i ≤ pen n ∨ i = Fin.last _ := by
  induction (show Fin (n+2) from i) using Fin.lastCases with
  | last => exact .inr rfl
  | cast j => exact .inl (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))

lemma ses_head (X : Flags ⦋n+1⦌ C) (i : V ⦋n+1⦌) :
    ∀ (a : map (lo n) (head i) ⟶ head i) (b : head i ⟶ map (hi n) (head i)),
      SES (X.obj.map a) (X.obj.map b) := by
  rw [map_lo]
  rcases pen_or_last i with h | rfl
  · rw [min_eq_left h, map_hi_zero h]
    intro a b
    rw [show a = 𝟙 _ by subsingleton]
    exact SES.of_zero_right (X.isFlag.diag_zero _) _ _
  · rw [min_eq_right (pen_lt n).le, map_hi_total]
    exact fun _ _ => X.ses_ambient _

variable (C n)

def inc : (res C (lo n)).F ⟶ 𝟭 (Flags ⦋n+1⦌ C) :=
  Arr.trans C (lo n) (𝟙 _) (fun _ => min_le_left ..)

def quot : 𝟭 (Flags ⦋n+1⦌ C) ⟶ (res C (hi n)).F :=
  Arr.trans C (𝟙 _) (hi n) (fun _ => le_max_left ..)

lemma ses : SES (inc C n) (quot C n) :=
  (ses_app_iff ..).mpr fun X => ses_of_head _ _ fun i => ses_head X i _ _


variable {C n}

lemma hi_lift (X : Flags ⦋n+1⦌ C) {Y : Flags ⦋n+1⦌ C}
    (f : ((res C (hi n)).F.obj X).ambient ⟶ Y.ambient) :
    ∃ g : (res C (hi n)).F.obj X ⟶ Y, ambMap g = f := by
  refine lift_heads f fun i => ?_
  rcases pen_or_last i with h|rfl
  · have z : IsZero (X.obj.obj (map (hi n) (head i))) := by
      rw [map_hi_zero h]; exact X.isFlag.diag_zero _
    exact ⟨0, z.eq_of_src ..⟩
  · rw [embed_last, embed_last]
    exact ⟨_, Category.comp_id _⟩

lemma splittable (sp : SplitExact C) (X : Flags ⦋n+1⦌ C) :
    ∃ r, r ≫ (quot C n).app X = 𝟙 _ := by
  obtain ⟨f, hf⟩ := sp ((eval (total _)).exact.map ((ses C n).app X))
  obtain ⟨g, rfl⟩ := hi_lift X (Y := X) f
  exact ⟨g, ambient_ext hf⟩

lemma biprod (sp : SplitExact C) (X : Flags ⦋n+1⦌ C) :
    Nonempty (BiprodData ((res C (lo n)).F.obj X) ((res C (hi n)).F.obj X) X) := by
  obtain ⟨r, hr⟩ := splittable sp X
  obtain ⟨b, -⟩ := ((ses C n).app X).split r hr
  exact ⟨b⟩


open SC
variable [IsExact C] {W : Type} [AddCommGroup W] {i : ℤ}

lemma vanishes (sp : SplitExact C) (hn : n > 0)
    (f : (bar (Core (Flags ⦋n+1⦌ C))).H i →+ W)
    (hf : IsAdditive f)
    (hd : ∀ α : ⦋n+1⦌ ⟶ ⦋n+1⦌, ¬ Mono α →
      ∀ x, f ((barMap (res C α).F.core).H i x) = 0)
    (x : (bar (Core (Flags ⦋n+1⦌ C))).H i) :
    f x = 0 := by
  have e := hf.ses ((IsExactFn.before (Core.inclusion _)).map (ses C n))
    (fun x => splittable sp x.of) x
  change f ((barMap (𝟭 _)).H i x) = _ at e
  rw [barMap_id, Cx.Hom.id_H, AddMonoidHom.id_apply] at e
  rw [e]
  exact (congrArg₂ (· + ·) (hd _ (lo_deg n) x) (hd _ (hi_deg n hn) x)).trans (add_zero _)


/-- Triangle relation on core homology. -/
lemma triangle (sp : SplitExact C)
    (f : (bar (Core C)).H i →+ W) (hf : IsAdditive f)
    (x : (bar (Core (Flags ⦋2⦌ C))).H i) :
    f ((barMap (eval (total ⦋2⦌) (C := C)).F.core).H i x) =
      f ((barMap (eval (head 1) (a := ⦋2⦌) (C := C)).F.core).H i x) +
      f ((barMap (eval (tail 1) (a := ⦋2⦌) (C := C)).F.core).H i x) := by
  have s : SES (evalMap (headMap (Fin.le_last (1 : V ⦋2⦌))) (C := C))
      (evalMap (fromHead (tail 1))) :=
    (ses_app_iff ..).mpr fun X => ses_ambient X 1
  have s' := (IsExactFn.before (Core.inclusion _)).map s
  exact hf.ses s' (fun x => sp (s'.app x)) x

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction.Peel
