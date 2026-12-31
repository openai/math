module

public import OAI.NumberTheory.Langlands.Probe.Broad
import OAI.NumberTheory.Langlands.DG.CurryNat
public import OAI.NumberTheory.Langlands.Probe.WarpAPI
import OAI.NumberTheory.Langlands.QFree.QMap
public import OAI.NumberTheory.Langlands.DG.Shuffle
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.CategoryTheory.Products.Basic
import OAI.NumberTheory.Langlands.DG.Kill
import OAI.NumberTheory.Langlands.DG.MoritaTensor
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.TwNatural
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.DG.Quasi
import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.Probe.CurryAPI
import OAI.NumberTheory.Langlands.DG.DiagZero

/-!
# Tools for currying probes

* Morita maps through additional zero relations (including tensor shapes)
* Bilinear pairing of free linear categories
* Extension to complexes
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Shape

open _root_.CategoryTheory Limits

variable {K L : Shape} (p : K.Obj → Prop) (q : L.Obj → Prop)

/-- Vanishes on prescribed vertices. -/
def Dark {T : DGCat} (X : Diag K T) : Prop := ∀ i, p i → IsZero (X.ob i)

lemma Dark.of_iso {p} {T : DGCat} {X Y : Diag K T} (h : Dark p X) (e : X ≅ Y) : Dark p Y :=
  fun i hi => (h i hi).of_iso ((vert T i).h.mapIso e).symm

abbrev nozzle : K.Hom (K.kill p) := (K.zeros p).incl

lemma dark_pull {T : DGCat} (X : Diag (K.kill p) T) :
    Dark p (((nozzle p).pull T).obj X) :=
  killed X

lemma qff_nozzle (T : DGCat) : ((nozzle p).pull T).QFF :=
  fun X Y => Chain.quasiIso_of_bijective _ ((K.zeros p).bijective X Y)

/-- A map respects the zero relations both ways on stable targets. -/
def Dims (r : K.Hom L) : Prop :=
  ∀ (T : DGCat.{0}) [Stable T] (X : Diag L T), Dark q X ↔ Dark p ((r.pull T).obj X)

namespace Dims

variable {p q} {r : K.Hom L} (h : Dims p q r)

include h

lemma preserve {T : DGCat.{0}} (X : Diag (L.kill q) T) (i) (hi : p i) :
    IsZero (X.ob (((nozzle q).comp r).obj i)) := by
  let Y := ((tw.ι T).post _).obj X
  have z := ((h _ _).mp (dark_pull q Y)) i hi
  have := (tw.ι_qff T).faithful
  exact (IsZero.iff_id_eq_zero _).mpr <| (tw.ι T).h.map_injective <| z.eq_of_src _ _

/-- Induced map of shapes. -/
abbrev jet (h : Dims p q r) : (K.kill p).Hom (L.kill q) :=
  liftKill _ (fun X => h.preserve X)

lemma jet_nozzle : h.jet.comp (nozzle p) = (nozzle q).comp r := rfl

lemma square (T : DGCat) :
    ((nozzle p).pull T).comp (h.jet.pull T) =
      (r.pull T).comp ((nozzle q).pull T) := by
  rw [← Hom.comp_pull, h.jet_nozzle, Hom.comp_pull]

set_option backward.isDefEq.respectTransparency.types false in
lemma morita (m : r.Morita) : h.jet.Morita := by
  intro T _
  constructor
  · have a := (m T).1.comp (qff_nozzle q T)
    rw [← h.square] at a
    intro X Y n
    have b := a X Y n
    change Function.Bijective ((Chain.comp _ _).homology _) at b
    rw [Chain.comp_homology] at b
    exact ((qff_nozzle p T _ _ n).of_comp_iff' _).mp b
  · constructor
    intro Y
    have := (m T).2
    obtain ⟨X,⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (r.pull T).h)
      (((nozzle p).pull T).obj Y)
    have z := (h T X).mpr ((dark_pull p Y).of_iso e.symm)
    refine ⟨promoteKill X z, ⟨?_⟩⟩
    haveI := (qff_nozzle p T).full
    haveI := (qff_nozzle p T).faithful
    apply ((nozzle p).pull T).h.preimageIso
    change (((nozzle p).pull T).comp (h.jet.pull T)).obj _ ≅ _
    rw [h.square, Strict.comp_obj, nozzle, promoteKill,
      Marks.pull_promote _ _ ((L.holds_zeros q X).mpr z)]
    exact e

end Dims

/-- Disjunction of vertex relations on a tensor shape. -/
def unionDark (i : (K.tensor L).Obj) : Prop := p i.1 ∨ q i.2

open Box

/-- Killing the union on the tensor product imposes the same relations
as tensoring the two killed shapes. -/
@[instance_reducible]
def spindle : ((K.kill p).tensor (L.kill q)).Hom ((K.tensor L).kill (unionDark p q)) :=
  .ofMarked (K.tensor L).rid (by
    intro i j a h
    cases h with
    | left v h =>
      rcases h with h | ⟨h,k,rfl⟩
      · exact .inl (Mark.left (K := K) (L := L) v h)
      · refine .inr ⟨.inl h,.inl k,?_⟩
        change pair K L 0 _ = _
        rw [map_zero, LinearMap.zero_apply]
    | right u h =>
      rcases h with h | ⟨h,k,rfl⟩
      · exact .inl (Mark.right (K := K) (L := L) u h)
      · refine .inr ⟨.inr h,.inr k,?_⟩
        change pair K L _ 0 = _
        rw [map_zero])

lemma spindle_inl (v) :
    (spindle p q).comp (((K.kill p).inl v).comp (nozzle p)) =
      (nozzle (unionDark p q)).comp (K.inl v) := rfl

lemma spindle_inr (u) :
    (spindle p q).comp (((L.kill q).inr u).comp (nozzle q)) =
      (nozzle (unionDark p q)).comp (L.inr u) := rfl

private abbrev weak : (K.tensor L).Hom ((K.kill p).tensor (L.kill q)) :=
  .ofMarked (K.tensor L).rid (by
    intro i j a h
    cases h with
    | left v h => exact Mark.left (K := K.kill p) (L := L.kill q) v (.inl h)
    | right u h => exact Mark.right (K := K.kill p) (L := L.kill q) u (.inl h))

lemma spindle_morita : (spindle p q).Morita := by
  have a {T : DGCat.{0}} (X : Diag ((K.kill p).tensor (L.kill q)) T) (i) (hi : unionDark p q i) :
      IsZero (X.ob ((weak p q).obj i)) := by
    rcases hi with hi|hi
    · exact killed ((((K.kill p).inl (L := L.kill q) i.2).pull T).obj X) _ hi
    · exact killed ((((L.kill q).inr (K := K.kill p) i.1).pull T).obj X) _ hi
  let b := liftKill (weak p q) a
  have l : b.comp (spindle p q) = .id _ := rfl
  have r : (spindle p q).comp b = .id _ := rfl
  intro T _
  refine Strict.qEquiv_of_cancel (b.pull T) ?_ ?_
  · rw [← Hom.comp_pull, r, Hom.id_pull]
  · rw [← Hom.comp_pull, l, Hom.id_pull]

end OAI.NumberTheory.Langlands.DG.Shape

namespace OAI.NumberTheory.Langlands.QFree

/-!
## Bilinear pairing of free linear categories
-/

open _root_.CategoryTheory DG
open scoped TensorProduct

variable {A B C : Type} [Category.{0} A] [Category.{0} B] [Category.{0} C]
  (F : A × B ⥤ C) (hf : F.FullyFaithful)

namespace Pair

def basis (x y : QFree A) : Module.Basis (x.obj ⟶ y.obj) ℚ (x ⟶ y) :=
  Module.Basis.ofRepr coeff

private lemma basis_apply (x y : QFree A) (f) : basis x y f = gen f := by
  apply coeff.injective
  exact (basis x y).repr_self _

abbrev val (a : QFree A) (b : QFree B) : QFree C := of (F.obj (a.obj,b.obj))

def hom (hf : F.FullyFaithful) {a a' : QFree A} {b b' : QFree B} :
    (a ⟶ a') ⊗[ℚ] (b ⟶ b') ≃ₗ[ℚ] (val F a b ⟶ val F a' b') :=
  ((basis a a').tensorProduct (basis b b')).equiv (basis _ _)
    (hf.homEquiv (X := (a.obj,b.obj)) (Y := (a'.obj,b'.obj)))

variable {a a' a'' : QFree A} {b b' b'' : QFree B}

lemma hom_gen (f : a.obj ⟶ a'.obj) (g : b.obj ⟶ b'.obj) :
    hom F hf (gen f ⊗ₜ gen g) = gen (F.map (f,g)) := by
  rw [← basis_apply, ← basis_apply _ _ g, ← Module.Basis.tensorProduct_apply,
    hom, Module.Basis.equiv_apply, basis_apply]
  rfl

def bil (hf : F.FullyFaithful) {a a' : QFree A} {b b' : QFree B} :
    (a ⟶ a') →ₗ[ℚ] (b ⟶ b') →ₗ[ℚ] (val F a b ⟶ val F a' b') :=
  TensorProduct.curry (hom F hf).toLinearMap

lemma comp (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    hom F hf ((f ≫ f') ⊗ₜ (g ≫ g')) =
      hom F hf (f ⊗ₜ g) ≫ hom F hf (f' ⊗ₜ g') := by
  let s := @bil A B C _ _ _ F hf
  refine by_gen (((bil F hf).flip (g ≫ g')).comp (mul.flip f'))
    ((mul.flip (s f' g')).comp ((bil F hf).flip g)) (fun f => ?_) f
  refine by_gen (((bil F hf).flip (g ≫ g')).comp (mul (gen f)))
    ((mul (s (gen f) g)).comp ((bil F hf).flip g')) (fun f' => ?_) f'
  refine by_gen ((s (gen f ≫ gen f')).comp (mul.flip g'))
    ((mul.flip (s (gen f') g')).comp (s (gen f))) (fun g => ?_) g
  refine by_gen ((s (gen f ≫ gen f')).comp (mul (gen g)))
    ((mul (s (gen f) (gen g))).comp (s (gen f'))) (fun g' => ?_) g'
  change hom F hf ((gen f ≫ gen f') ⊗ₜ (gen g ≫ gen g')) =
    hom F hf (gen f ⊗ₜ gen g) ≫ hom F hf (gen f' ⊗ₜ gen g')
  rw [← gen_comp, ← gen_comp, hom_gen, hom_gen, hom_gen, ← gen_comp, ← F.map_comp]
  rfl

end Pair

@[instance_reducible]
def pairing (hf : F.FullyFaithful) : Bilin (QFree A) (QFree B) (QFree C) where
  obj := Pair.val F
  hom _ _ _ _ := Pair.hom F hf
  id a b := by
    rw [← gen_id a, ← gen_id b, Pair.hom_gen]
    change gen (F.map (𝟙 _)) = _
    rw [F.map_id]
    rfl
  comp := Pair.comp F hf

lemma covers [F.EssSurj] : (pairing F hf).Covers := by
  intro c
  obtain ⟨⟨a,b⟩,⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F) c.obj
  exact ⟨of a,of b,⟨inclusion.mapIso e⟩⟩

lemma left (b : QFree B) :
    (pairing F hf).left b = map (Prod.sectL _ b.obj ⋙ F) := by
  refine ext_functor _ _ (fun _ => rfl) (fun a a' f => ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, map_gen]
  exact Pair.hom_gen F hf f (𝟙 _)

lemma right (a : QFree A) :
    (pairing F hf).right a = map (Prod.sectR a.obj _ ⋙ F) := by
  refine ext_functor _ _ (fun _ => rfl) (fun b b' g => ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, map_gen]
  exact Pair.hom_gen F hf (𝟙 _) g

end OAI.NumberTheory.Langlands.QFree

namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory Shape

lemma Shape.Hom.Morita.extend_bar {K L : Shape} {r : K.Hom L}
    (h : r.Morita) (m : r.Mono) {T : DGCat.{0}} [Stable T] (s : K.Hom T.bar) :
    ∃ t : L.Hom T.bar, t.comp r = s := by
  have v : (r.pull T).TrivFib := ⟨r.pull_fib m T,h T⟩
  obtain ⟨t,e⟩ := v.obj_surjective ((s.pull T).obj T.eta)
  exact ⟨t.barMap, by
    rw [← pull_barMap, e, pull_barMap, T.eta_barMap_id, id_comp]⟩

namespace Bilin

variable {A B C : Type} [Category.{0} A] [Category.{0} B] [Category.{0} C]
  [Preadditive A] [Preadditive B] [Preadditive C] [Linear ℚ A] [Linear ℚ B] [Linear ℚ C]
  (s : Bilin A B C)

variable (A) in
abbrev tip : (lin A).bar.Hom (cpx A).bar := (tw.ι _).bar

/-- Shuffle prolonged to complexes. -/
structure Rail where
  map : ((cpx A).bar.tensor (cpx B).bar).Hom (cpx C).bar
  square : map.comp ((tip A).tensor (tip B)) = (tip C).comp s.shuffle
  morita : map.Morita

lemma morita_tip [MoritaLaw] : (tip A).Morita :=
  fun T _ => (tw.pre_ι _ T).2

lemma nonempty_rail [MoritaLaw] [ShuffleLaw] (c : s.Covers) : Nonempty s.Rail := by
  have v : ((tip A).tensor (tip B)).Morita := morita_tip.tensor morita_tip
  obtain ⟨t,e⟩ := v.extend_bar
    (Hom.tensor_mono (tw.ι_mono _) (tw.ι_mono _)) ((tip C).comp s.shuffle)
  have m := morita_tip.comp (ShuffleLaw.morita s c)
  rw [← e] at m
  exact ⟨⟨t,e,m.outer v⟩⟩

namespace Rail

variable {s} (r : s.Rail)

lemma left {b} (F : A ⥤ C) [F.Additive] (f : s.left b = F) :
    (r.map.comp (inl _ ((tip B).obj b))).comp (tip A) =
      (cpx.map F).bar.comp (tip A) := by
  subst F
  erw [Hom.comp_assoc, ← Hom.tensor_inl, ← Hom.comp_assoc, r.square,
    Hom.comp_assoc, shuffle_inl]
  simp only [tip, ← Strict.comp_bar, cpx.map_def, tw.ι_tw]

lemma right {a} (F : B ⥤ C) [F.Additive] (f : s.right a = F) :
    (r.map.comp (inr _ ((tip A).obj a))).comp (tip B) =
      (cpx.map F).bar.comp (tip B) := by
  subst F
  erw [Hom.comp_assoc, ← Hom.tensor_inr, ← Hom.comp_assoc, r.square,
    Hom.comp_assoc, shuffle_inr]
  simp only [tip, ← Strict.comp_bar, cpx.map_def, tw.ι_tw]

end Rail
end Bilin
end OAI.NumberTheory.Langlands.DG

/-!
# Currying theorem for probes

Via bilinear pairing of free Linear categories, shuffle prolonged to their
complexes, and recognition of Koszul zeros via slices on generators.
-/

namespace OAI.NumberTheory.Langlands.DG.Shape.Hom

open _root_.CategoryTheory Limits

variable {K L M : Shape} {T : DGCat}

/-- Shape maps agreeing after restriction with fully faithful pullback. -/
lemma pull_iso (i : K.Hom L) (h : (i.pull T).QFF) (r s : L.Hom M)
    (e : r.comp i = s.comp i) : Nonempty ((r.pull T).h ≅ (s.pull T).h) := by
  have := h.full
  have := h.faithful
  refine ⟨((Functor.whiskeringRight ..).obj (i.pull T).h).preimageIso (eqToIso ?_)⟩
  change (r.pull T).h ⋙ _ = (s.pull T).h ⋙ _
  rw [← Strict.comp_h, ← Strict.comp_h, ← comp_pull, ← comp_pull, e]

lemma pull_zero (i : K.Hom L) (h : (i.pull T).QFF) (r s : L.Hom M)
    (e : r.comp i = s.comp i) (X : Diag M T) (j : L.Obj) :
    IsZero (X.ob (r.obj j)) ↔ IsZero (X.ob (s.obj j)) := by
  let v := (vert T j).h.mapIso ((i.pull_iso h r s e).some.app X)
  exact ⟨fun z => z.of_iso v.symm, fun z => z.of_iso v⟩

lemma pull_extend (i : K.Hom L) (h : (i.pull T).QFF) (r : L.Hom M) (X : Diag M T)
    (z : ∀ j, IsZero (X.ob (r.obj (i.obj j)))) :
    ∀ k, IsZero (X.ob (r.obj k)) := by
  let Y := (r.pull T).obj X
  have := h.faithful
  have q : IsZero ((i.pull T).h.obj Y) := Diag.isZero_of_ob z
  have a : IsZero Y := (IsZero.iff_id_eq_zero _).mpr <|
    (i.pull T).h.map_injective (q.eq_of_src _ _)
  exact fun k => (vert T k).h.map_isZero a

end OAI.NumberTheory.Langlands.DG.Shape.Hom

namespace OAI.NumberTheory.Langlands.Probe.Blend

open _root_.CategoryTheory DG Shape Limits Bilin AxisSum

variable {ι κ : Type} (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  (d : ι → ℕ) (e : κ → ℕ)

local instance : (join G d e).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (join G d e) (unjoin G d e)
    (eqToIso (join_unjoin G d e).symm) (eqToIso (unjoin_join G d e))).isEquivalence_functor

abbrev pair : Bilin (Line G d) (Line G e) (Line G (Sum.elim d e)) :=
  QFree.pairing (join G d e) (.ofFullyFaithful _)

lemma covers : (pair G d e).Covers := QFree.covers _ _

abbrev raw := (cpx (Line G d)).bar

abbrev ask : (raw G d).Obj → Prop := (spec G d).rel

abbrev gen : (lin (Line G d)).bar.Hom (raw G d) := tip _

abbrev both := unionDark (ask G d) (ask G e)

variable {G d e} (r : (pair G d e).Rail)

lemma left (y) :
    (r.map.comp (inl _ (corner e y))).comp (gen G d) =
      (cpx.map (lineL d e y)).bar.comp (gen G d) :=
  r.left (b := bundle e y) _ (QFree.left ..)

lemma right (x) :
    (r.map.comp (inr _ (corner d x))).comp (gen G e) =
      (cpx.map (lineR d e x)).bar.comp (gen G e) :=
  r.right (a := bundle d x) _ (QFree.right ..)

variable [MoritaLaw]

lemma qff (T : DGCat) [Stable T] : ((gen G d).pull T).QFF :=
  (morita_tip.pull T).1

section

variable {T : DGCat} [Stable T] (X : Diag (raw G (Sum.elim d e)) T)

lemma atL (x y i) {h : G} (hh : 0 ≤ h) :
    IsZero (X.ob (r.map.obj (ks d x i hh,corner e y))) ↔
      IsZero (X.ob (ks (Sum.elim d e) (Sum.elim x y) (.inl i) hh)) := by
  rw [← map_ksL]
  exact (gen G d).pull_zero (qff T) _ _ (left r y) X (ks d x i hh)

lemma atR (x y i) {h : G} (hh : 0 ≤ h) :
    IsZero (X.ob (r.map.obj (corner d x,ks e y i hh))) ↔
      IsZero (X.ob (ks (Sum.elim d e) (Sum.elim x y) (.inr i) hh)) := by
  rw [← map_ksR]
  exact (gen G e).pull_zero (qff T) _ _ (right r x) X (ks e y i hh)

end

lemma dims : Dims (both G d e) (ask G (Sum.elim d e)) r.map := by
  intro T _ X
  constructor
  · rintro u ⟨a,b⟩ (l|l)
    · change ask _ _ a at l
      obtain ⟨x,i,h,hh,rfl⟩ := l
      refine (gen G e).pull_extend (qff T) (r.map.comp (inr _ (ks d x i hh))) X ?_ b
      rintro ⟨⟨y⟩⟩
      exact (atL r X x y i hh).mpr (u _ ⟨_,_,_,_,rfl⟩)
    · change ask _ _ b at l
      obtain ⟨y,i,h,hh,rfl⟩ := l
      refine (gen G d).pull_extend (qff T) (r.map.comp (inl _ (ks e y i hh))) X ?_ a
      rintro ⟨⟨x⟩⟩
      exact (atR r X x y i hh).mpr (u _ ⟨_,_,_,_,rfl⟩)
  · rintro u _ ⟨w,i,h,hh,rfl⟩
    rw [show w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) from
      funext (by rintro (_|_) <;> rfl)]
    cases i
    · rw [← atL r]
      exact u _ (.inl ⟨_,_,_,_,rfl⟩)
    · rw [← atR r]
      exact u _ (.inr ⟨_,_,_,_,rfl⟩)

abbrev warp : ((shape G d).tensor (shape G e)).Hom (shape G (Sum.elim d e)) :=
  (dims r).jet.comp (spindle _ _)

lemma morita : (warp r).Morita :=
  ((dims r).morita r.morita).comp (spindle_morita _ _)

abbrev slot := (nozzle (ask G d)).comp (gen G d)

lemma warp_inr (x) :
    ((warp r).comp (inr _ (corner d x))).comp slot =
      (mapR d e x).comp slot := by
  unfold warp slot
  rw [← Hom.comp_assoc, Hom.comp_assoc _ _ (inr ..), Hom.comp_assoc _ (dims r).jet,
    spindle_inr, ← Hom.comp_assoc _ (dims r).jet, Dims.jet_nozzle, ← Hom.comp_assoc _ (mapR d e x)]
  change _ = (((admitsR d e x).map.comp (spec G e).incl).comp _)
  rw [KillSpec.Allows.map_incl]
  simp only [Hom.comp_assoc]
  rw [← Hom.comp_assoc _ r.map, right]
  rfl

lemma warp_inl (x) :
    ((warp r).comp (inl _ (corner e x))).comp slot =
      (mapL d e x).comp slot := by
  unfold warp slot
  rw [← Hom.comp_assoc, Hom.comp_assoc _ _ (inl ..), Hom.comp_assoc _ (dims r).jet,
    spindle_inl, ← Hom.comp_assoc _ (dims r).jet, Dims.jet_nozzle, ← Hom.comp_assoc _ (mapL d e x)]
  change _ = (((admitsL d e x).map.comp (spec G d).incl).comp _)
  rw [KillSpec.Allows.map_incl]
  simp only [Hom.comp_assoc]
  rw [← Hom.comp_assoc _ r.map, left]
  rfl

variable (T : DGCat) [Stable T]

lemma qff_slot : ((slot (d := d) (G := G)).pull T).QFF := by
  rw [slot, Hom.comp_pull]
  exact (qff T).comp (qff_nozzle _ T)

def cur : AxisCurry G d e T where
  cur := (curry _ _ T).comp ((warp r).pull T)
  equiv := ((curry_qEquiv _ _ T).comp ((morita r).pull T)).isEquivalence
  slice x := by
    rw [eval, ← Strict.comp_h, ← Strict.comp_assoc, vert_curry, ← Hom.comp_pull]
    exact Hom.pull_iso slot (qff_slot T) _ _ (warp_inr r x)

end OAI.NumberTheory.Langlands.Probe.Blend

namespace OAI.NumberTheory.Langlands.Probe
open DG

public theorem curryAPI [MoritaLaw] [ShuffleLaw] : CurryAPI where
  nonempty d e T :=
    (Bilin.nonempty_rail _ (Blend.covers _ d e)).map (fun r => Blend.cur r T)

end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe
open DG Blend

public theorem warpAPI [MoritaLaw] [ShuffleLaw] : WarpAPI where
  warp G _ _ _ _ _ d e := by
    obtain ⟨r⟩ := Bilin.nonempty_rail _ (covers G d e)
    refine ⟨warp r,fun x y => ?_⟩
    exact (congrArg (fun (f : Shape.Hom _ _) => f.obj (bundle e y)) (warp_inr r x)).trans
      (AxisSum.mapR_corner d e x y)

end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe.Blend

open _root_.CategoryTheory DG Shape AxisSum CategoryTheory.Functor

variable {ι κ G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  {d : ι → ℕ} {e : κ → ℕ}

lemma lines_slot {T : DGCat} (f : Diag (shape G d) T) :
    lines f = lin.ι _ ⋙ ((slot.pull T).obj f).h := by
  rw [slot, Hom.comp_pull]
  change (lin.ι _ ⋙ (tw.ι _).h) ⋙ ((spec G d).under f).h = _
  rw [Functor.assoc, ← Strict.enh_h, ← DGCat.Obj.comp_h]
  rfl

lemma panel_slot (T : DGCat) :
    panel G d T =
      (lin.ι _ ⋙ (underlying _ T).flip) ⋙ (whiskeringLeft ..).obj (slot.pull T).h :=
  KillSpec.Allows.panel_ext (fun f => lines_slot f)
    (fun α x => heq_of_eq (atV_pull slot α x).symm)


lemma panel_congr {L : Shape} (T : DGCat)
    {f g : (shape G d).Hom L} (h : f.comp slot = g.comp slot) :
    panel G d T ⋙ (whiskeringLeft ..).obj (f.pull T).h =
    panel G d T ⋙ (whiskeringLeft ..).obj (g.pull T).h := by
  have t : (f.pull T).h ⋙ (slot.pull T).h = (g.pull T).h ⋙ (slot.pull T).h := by
    rw [← Strict.comp_h, ← Strict.comp_h, ← Hom.comp_pull, ← Hom.comp_pull, h]
  rw [panel_slot]
  simp only [Functor.assoc, ← whiskeringLeft_obj_comp, t]

variable [MoritaLaw]

lemma broad (r : (pair G d e).Rail) (T : DGCat) [Stable T] :
    (cur r T).Broad where
  left y := by
    change _ ⋙ (whiskeringLeft ..).obj (((curry ..).comp ((warp r).pull T)).h ⋙ _) = _
    rw [← Strict.comp_h, ← Strict.comp_assoc, post_vert_curry, ← Hom.comp_pull, ← panel_resL]
    exact panel_congr T (warp_inl r y)
  right x := by
    change _ ⋙ (whiskeringLeft ..).obj (((curry ..).comp ((warp r).pull T)).h ⋙ _) = _
    rw [eval, ← Strict.comp_h, ← Strict.comp_assoc, vert_curry, ← Hom.comp_pull, ← panel_resR]
    exact panel_congr T (warp_inr r x)

end OAI.NumberTheory.Langlands.Probe.Blend

namespace OAI.NumberTheory.Langlands.Probe
open DG

public theorem broadAPI [MoritaLaw] [ShuffleLaw] : BroadAPI where
  exists_broad {_ _ G} _ _ _ d e T _ := by
    obtain ⟨r⟩ := Bilin.nonempty_rail _ (Blend.covers G d e)
    exact ⟨_,Blend.broad r T⟩

end OAI.NumberTheory.Langlands.Probe
