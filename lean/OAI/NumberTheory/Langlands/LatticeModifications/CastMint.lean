module
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
public import OAI.NumberTheory.Langlands.LatticeModifications.Pile
public import OAI.NumberTheory.Langlands.DG.Db
import OAI.NumberTheory.Langlands.BUPReflect
import OAI.NumberTheory.Langlands.DG.Db.IntegerShows
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.BUP.IntegralMatch.Bend.IntegerUltra

/-!
# Casting

Derived-category proofs of Mint, Coin, Pile. For Mint, build the master as a
bounded ultrapower of Db; it admits comparison by the rolled-up realization.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastMint

open _root_.CategoryTheory DG Filter

set_option backward.isDefEq.lazyProjDelta false

private theorem scales {H : Heart} {Y : Mint H} {r} (y : Y.Good r) :
    letI := y.metal.integral.iMeasured; Y.lift.Scales r :=
  letI := y.metal.integral.iMeasured
  ⟨y.exact, fun X => (y.metal.integral.iMeasured_length _).trans (y.mass X), y.pos.le⟩

section Master

variable [Db.Law]

private abbrev derived (H : Heart) : Metal where
  C := Db H.C
  price := Db.price H.C

private theorem realizes {H : Heart} {Y : Mint H} {r} (y : Y.Good r) :
    ∃ f : (derived H).C ⟶ Y.metal.C, f.Shows (derived H).price Y.metal.price r ∧
      Nonempty (Db.up H.C ⋙ f.h ≅ Y.up) := by
  obtain ⟨F, e⟩ := Db.realize y.exact
  exact ⟨_, Db.shows_realize y.metal.integral (scales y) y.pos e,
    ⟨Functor.isoWhiskerLeft _ (DMap.hMk F) ≪≫ eqToIso e⟩⟩

variable [BUP.Law] {I : Type} (U : UFrame I) [U.CI]

-- A complete mint based on Db.
private theorem base (H : Heart) :
    let M := Metal.pack U (fun _ => derived H)
    let g := (Metal.bup U (fun _ => derived H)).diagonal
    ∃ lift : AF H.C M.heart,
      (Mint.mk (H := H) M lift).Good 1 ∧
      (Mint.mk (H := H) M lift).up = Db.up H.C ⋙ g.h := by
  intro M g
  have m := Metal.matchesNow U (fun _ => derived H)
  have t : M.Good := ⟨m.integral (.of_forall fun _ => Db.integral H.C), m.complete⟩
  have s : g.Shows (Db.price H.C) M.price 1 := m.diagonal_shows (Db.integral H.C).regular
  have a : (Db.price H.C).TExact (-1/2) M.price.toCuts (-1/2) g.h :=
    ⟨g.exact, fun _ x => ⟨s.high x.1, s.low x.2⟩⟩
  refine ⟨(Db.unit H.C).seq a.heart, ⟨t, ?_, one_pos, ?_⟩, rfl⟩
  · exact fun _ _ _ _ _ x => a.heart_exact (Db.unit_exact H.C x)
  · exact fun X => (s.mass ((Db.up H.C).obj X)).trans
      (congrArg _ (Db.up_mass H.C X))

include U in
private theorem master (H : Heart) : ∃ A : Mint H, A.Master := by
  obtain ⟨lift, t, e⟩ := base U H
  refine ⟨_, ⟨t, ?_⟩⟩
  intro Y r y
  obtain ⟨f, s, ⟨i⟩⟩ := realizes y
  let K := Metal.bup U (fun _ => derived H)
  let L := Metal.bup U (fun _ => Y.metal)
  have m := Metal.matchesNow U (fun _ => derived H)
  have n := Metal.matchesNow U (fun _ => Y.metal)
  let l := K.send L id (fun _ => f)
  refine ⟨Metal.pack U (fun _ => Y.metal), Metal.pack_good (fun _ => y.metal),
    l, L.diagonal, m.send_shows n tendsto_id (.of_forall fun _ => s),
    y.metal.shows_pack, ?_⟩
  rw [e]
  have q : K.diagonal ≫ l = f ≫ L.diagonal := BUP.Mirror.square m n s
  let p := (DMap.hComp K.diagonal l).symm ≪≫
    eqToIso (congrArg DMap.h q) ≪≫ DMap.hComp f L.diagonal
  exact ⟨Functor.isoWhiskerLeft (Db.up H.C) p ≪≫ Functor.isoWhiskerRight i L.diagonal.h⟩

end Master

public theorem mintLaw [Db.Law] [BUP.Law] : MintLaw :=
  ⟨master UFrame.omega⟩

public theorem pileLaw [BUP.Law] : PileLaw where
  pile {I} U _ _ {H} Y y := by
    have t : (Mint.pileBup U Y).IntegralMatch (fun i => (Y i).metal.price) :=
      ⟨Metal.matchesNow U _, fun i => (y i).metal.integral⟩
    let b : t.Bend (fun i => (H i).C) :=
      ⟨fun i => (Y i).lift, fun i => scales (y i)⟩
    refine ⟨⟨b.bridge⟩, ⟨?_, ?_⟩⟩
    · refine ⟨Metal.pack_good (fun i => (y i).metal), b.bridge_exact, one_pos, fun X => ?_⟩
      let := t.z_price.iMeasured
      exact (t.z_price.iMeasured_length _).symm.trans (b.bridge_scales.len_mul X)
    · -- Pile.Record: the bridge acts componentwise.
      refine ⟨⟨fun X => (b.lift X).2, fun _ => Iso.refl _, ?_⟩⟩
      intro X Z f
      exact (Category.comp_id _).trans ((b.bridge_map X Z f).trans (Category.id_comp _).symm)

open Limits

public theorem coinLaw [Db.Law] (quot : ∀ H : Heart,
    ∃ F : Enh (cpx H.C) (Db H.C), cpx.ι _ ⋙ F.h = Db.up _ ∧
      ∀ X, cpx.Acyclic X → IsZero (F.ob X)) : CoinLaw where
  realize {H Y _} y := by
    obtain ⟨G, e, g⟩ := quot H
    obtain ⟨F, h⟩ := Db.realize y.exact
    refine ⟨F.comp G, ?_, fun X a => F.h.map_isZero (g X a)⟩
    rw [DGCat.Obj.comp_h, ← Functor.assoc, e, h]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.CastMint
