module

public import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorAPI
public import OAI.NumberTheory.Langlands.TensorDense
import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
public import OAI.NumberTheory.Langlands.DensityExtension
public import OAI.NumberTheory.Langlands.FactorDenseIso
import OAI.NumberTheory.Langlands.OfCategoryBasic
import OAI.NumberTheory.Langlands.TransformationBasic

/-!
## Tensor factorization criterion

First use the subobject lifts to give a homomorphism of PP systems, respecting
cylinders (by faithful exact reflection). Dense extension gives the needed tensor
functor and comparison on generators. Finally extend the DIAGRAM comparison as a
tensor isomorphism by the density natural transformation lemma.
-/

namespace OAI.NumberTheory.Langlands.TensorFactor

open CategoryTheory.Langlands

open scoped Ac

universe u

variable {B R Y V : Ac.{u}}

noncomputable def conjugate [Abel V] {F G : AF B V} (i : AI F G) : F.pp.Hom G.pp where
  app {X} := (i.app X).hom.push
  app_top {X} := (Mor.push_top _).trans (i.app X).hom_epic.range
  app_bot := Mor.push_bot _
  app_sup := Mor.push_sup _
  app_inf {X} := (i.app X).hom_monic.push_inf
  app_map {X Y} f p := show
      (i.app Y).hom.push ((F.map f).push p) = (G.map f).push ((i.app X).hom.push p) by
    rw [← Mor.seq_push, ← Mor.seq_push, i.natural]
  app_pre {X Y} f p := show
      (i.app X).hom.push ((F.map f).pull p) = (G.map f).pull ((i.app Y).hom.push p) by
    rw [← (i.app X).hom_epic.pull_injective.eq_iff, (i.app X).hom_monic.pull_push,
      ← Mor.seq_pull, ← i.natural, Mor.seq_pull, (i.app Y).hom_monic.pull_push]

lemma first [HasDenseExtensions.{u}] [Abel R] [Abel Y] [Abel V]
    {F : AF B R} {H : AF B Y} {g : AF R V} {s : AF Y V}
    (d : F.SubquotDense) (eg : g.Exact) (es : s.Exact) (fs : s.Faithful)
    (i : AI (H.seq s) (F.seq g))
    (lift : ∀ {X} (U : Sb (F X)), ∃ U' : Sb (H X),
      (i.app X).hom.push (s.sub U') = g.sub U) :
    ∃ (j : AF R Y) (a : AI (F.seq j) H), j.Exact ∧
      ∀ {X} (U : Sb (F X)), (i.app X).hom.push (s.sub ((a.app X).hom.push (j.sub U))) = g.sub U := by
  let a : F.pp.Hom (F.seq g).pp := eg.hom.pull F
  let b : H.pp.Hom (F.seq g).pp := (conjugate i).comp (es.hom.pull H)
  have inj : b.Injective :=
    fun X _ _ e => fs.sub_injective ((i.app X).hom_monic.push_injective e)
  have le : a.range ≤ b.range := by
    rintro X _ ⟨p,rfl⟩
    exact lift p
  obtain ⟨j,ej,k,hk⟩ := d.exists_extension (a.liftThrough b inj le)
  exact ⟨j,k,ej,fun U => (congrArg b.app (hk U)).trans (a.app_liftThrough ..)⟩

variable [Tensor B] [Abel V] [Tensor V]

lemma cyl (F : TFun B V) {X} (Y) (p : Sb (F X)) {Z : V} {f : Mor Z (F X)}
    (hf : f.Monic) (e : f.range = p) :
    F.cylSb Y p = (f ▷ₐ F Y ≫ₐ (F.mul X Y).hom).range := by
  rw [TFun.cylSb, ← e, AF.sub_range_of_monic _ hf, ← Mor.range_seq]
  rfl

lemma seq_cyl [Abel R] [Tensor R] (F : TFun B R) {g : TFun R V} (eg : g.Exact)
    {X} (Y) (p : Sb (F X)) :
    (F.seq g).cylSb Y (g.sub p) = g.sub (F.cylSb Y p) := by
  rw [cyl (F.seq g) (X := X) _ (g.sub p) (eg.map_monic p.incl_monic) rfl, cyl _ _ _ p.incl_monic p.range_incl, eg.sub_range]
  change (_ ▷ₐ g (F Y) ≫ₐ (g.mul _ _).hom ≫ₐ g.map _).range = _
  rw [← Mor.seq_assoc, g.mul_nat_right, Mor.seq_assoc, ← AF.map_seq,
    (IsoA.hom_epic _).range_seq]

lemma ti_cyl {F G : TFun B V} (i : TI F G) {X} (Y) (p : Sb (F X)) :
    (i.app (X ⊗ₒ Y)).hom.push (F.cylSb Y p) = G.cylSb Y ((i.app X).hom.push p) := by
  have ep : (p.obj ◁ₐ (i.app Y).hom).Epic := ((tLeft p.obj).iso (i.app Y)).hom_epic
  rw [cyl F _ _ p.incl_monic p.range_incl,
    cyl G _ _ (p.incl_monic.seq (i.app X).hom_monic) (by rw [Mor.range_seq, p.range_incl]),
    ← Mor.range_seq, Mor.seq_assoc, i.mul, ← Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq,
    ← wl_seq_wr, Mor.seq_assoc, ep.range_seq]

variable [Abel R] [Tensor R] [TensorExact R] [Abel Y] [Tensor Y] [TensorExact Y]
variable {F : TFun B R}

lemma second
    [HasDenseExtensions.{u}] [TensorExtension.{u}]
    {H : TFun B Y} {g : TFun R V} {s : TFun Y V}
    (d : F.SubquotDense) (eg : g.Exact) (es : s.Exact) (fs : s.Faithful)
    (i : TI (H.seq s) (F.seq g))
    (lift : ∀ {X} (U : Sb (F X)), ∃ U' : Sb (H X),
      (i.app X).hom.push (s.sub U') = g.sub U) :
    ∃ (j : TFun R Y) (a : TI (F.seq j) H), j.Exact ∧
      ∀ {X} (U : Sb (F X)), (i.app X).hom.push (s.sub ((a.app X).hom.push (j.sub U))) = g.sub U := by
  obtain ⟨j,a,ej,ha⟩ := first d eg es fs i.toAI lift
  have hc (Z) {X} (U : Sb (F X)) :
      (a.app (X ⊗ₒ Z)).hom.push (j.sub (F.cylSb Z U)) =
        H.cylSb Z ((a.app X).hom.push (j.sub U)) := by
    apply fs.sub_injective
    apply (i.app (X ⊗ₒ Z)).hom_monic.push_injective
    rw [ha, ← seq_cyl H es, ti_cyl, ha, seq_cyl F eg]
  obtain ⟨m,hm,hu⟩ := TensorExtension.monoidal F H d ej a hc
  exact ⟨m.promote, ⟨⟨a, fun X Y => (Mor.seq_assoc ..).trans (hm X Y)⟩,
    (Mor.seq_assoc ..).trans hu⟩,ej,ha⟩

end OAI.NumberTheory.Langlands.TensorFactor

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

public theorem TensorFactorAPI.of_dense [HasDenseExtensions.{u}] [TensorExtension.{u}] :
    TensorFactorAPI.{u} := by
  constructor
  intro B R Y V _ _ _ _ _ _ _ _ _ F H g s d eg es fs i lift
  obtain ⟨j,a,ej,ha⟩ := TensorFactor.second d eg es fs i lift
  let asc : TI (F.seq (j.seq s)) ((F.seq j).seq s) :=
    ⟨⟨AI.refl ((F.seq j).seq s).toAF, by simp⟩, by simp⟩
  let k : TI (F.seq (j.seq s)) (F.seq g) := asc.trans ((a.post s).trans i)
  have app X : (k.app X).hom = s.map (a.app X).hom ≫ₐ (i.app X).hom :=
    Mor.aid_seq _
  have hk {X} (p : Sb (F X)) : (k.app X).hom.push ((j.seq s).sub p) = g.sub p := by
    rw [app, Mor.seq_push, ← ha, es.sub_push]
    exact congrArg (fun x => (i.app X).hom.push ((s.map (a.app X).hom).push x)) (ej.seq_sub _ p)
  obtain ⟨b,hb⟩ := d.exists_tensor_iso (h := j.seq s) (fun _ _ _ _ _ e => es (ej e)) eg k hk
  refine ⟨j,a.symm,b,ej,fun X => ?_⟩
  change s.map (a.app X).inv ≫ₐ _ = _
  rw [hb, app, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.aid_seq]

end OAI.NumberTheory.Langlands
