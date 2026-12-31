module

public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Table
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Transverse
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.MintTest

import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Wh arrows through iso seed edges at same width and mass -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory DG Lab Probe Emission XP Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

  {c : Seal.Mode}
  {w v : (x.scene U F m).seed.Obj}
  (u : (x.scene U F m).seed.edge w v)
  (p : (bare x U F m).test.Packet)

abbrev scroll : Tape (x.machine m) (port U F m w p).box (port U F m v p).box :=
  fun i => ((bare x U F m).stampMX ((bare x U F m).grove.mx _ u) p.val).val i
    ((x.viewer m).mask i)

abbrev pushed (c : Seal.Mode) := ((x.scene U F m).gen c).map u

section

variable {Y : Mint (bare x U F m).studio.heart}
  (S : (bare x U F m).studio.Sightline F.cone c Y)
  (l : (bare x U F m).roll.live w p)
  (l' : (bare x U F m).roll.live v p)
  (h : Ok U m (port U F m w p).box)
  (h' : Ok U m (port U F m v p).box)

lemma commute :
    ((bare x U F m).studio.seen F.cone c Y p).map (pushed u c) ≫
      mark U F m c Y S v p l' h' =
    mark U F m c Y S w p l h ≫ Y.up.map (rail h h' (scroll u p)) := by
  have n := S.naturality u p l l'
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) n).trans ?_)
  erw [mark, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_

  exact (Y.up.map_comp _ _).symm.trans ((congrArg _
    ((step x U).totalMap_hom _ _ h h' ((scroll u p).map (x.lamp m)))).trans
      (Y.up.map_comp _ _))

private lemma mark_iso : IsIso (mark U F m c Y S w p l h) :=
  let e := (step x U).totalIso _ h
  (Studio.Sightline.iso S w p l ≪≫ Y.up.mapIso ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩).isIso_hom

include S l l' in
lemma flip {d} (yg : Y.Good d) (i : IsIso (pushed u c)) :
    (rail h h' (scroll u p)).IsIso := by
  apply mint_iso yg
  have := mark_iso p S l h
  have := mark_iso p S l' h'
  have : IsIso (mark U F m c Y S w p l h ≫ Y.up.map (rail h h' (scroll u p))) := by
    rw [← commute _ _ _ _ l']
    infer_instance
  exact IsIso.of_isIso_comp_left (mark U F m c Y S w p l h) _

end


variable (w)
abbrev wide := (stem (bare x U F m) w).width
abbrev rate := seedRate (bare x U F m) w
variable {w}


variable (e : Table t U F a m)
include e

lemma Table.atOre (l : (bare x U F m).roll.live w p) :
    AtOre (m.station U F) (port U F m w p).box
      (rate w * (bare x U F m).test.rank p) :=
  let au := e.audit w p
  ⟨_,(au.floats l).valid,au.mass⟩

omit e in
private lemma slip {y} (k : Assay t U F a m y) {q q' : Batch (x.machine m).N} {b}
    (live : Live F a b y) (h : Swarm (m.station U F) b q) (h' : Swarm (m.station U F) b q')
    {d} (g : AtOre (m.station U F) q d) (g' : AtOre (m.station U F) q' d)
    {r r'} (v : Receipts.Valid U r) (v' : Receipts.Valid U r')
    (δ) (i : (rail (k.ok h) (k.ok h') δ).Monic)
    (Y : Mint (bare x U F m).studio.heart) :

    Same (Y.up.map (cut t U F a m y (k.ok h) r).incl ≫
            Y.up.map (rail (k.ok h) (k.ok h') δ))
      (Y.up.map (cut t U F a m y (k.ok h') r').incl) := by
  erw [← Functor.map_comp]
  refine same_up Y ((Sb.incl_monic _).seq i) (Sb.incl_monic _) ?_
  change ((cut t U F a m y (k.ok h) r).incl ≫ₐ rail (k.ok h) (k.ok h') δ).range =
    (cut t U F a m y (k.ok h') r').incl.range
  rw [Mor.range_seq,Sb.range_incl,Sb.range_incl]
  apply (len_faithful _).sb_eq (k.sends live h h' le_rfl v v' δ)
  rw [Length.sb_push_monic _ i,k.grade live h g v,k.grade live h' g' v']

lemma Table.flicker (hc : c.up) (ew : wide w = wide v) (er : rate w = rate v)
    (i : IsIso (pushed u c))
    {z y B} {f : B ⟶ ((x.scene U F m).gen c).obj w}
    (r : Wh t U F a m c z w y f) :
    Wh t U F a m c z v y (f ≫ pushed u c) := by
  have hy := r.choose
  obtain ⟨Y,yg⟩ := e.assay
  obtain ⟨S⟩ := e.sight yg c
  obtain ⟨k⟩ := e.ore y
  refine e.sparse hc hy ⟨_,_,yg,?_⟩
  filter_upwards [e.high w y hy] with z hz
  obtain ⟨p₀,lab,pOne,-⟩ := e.filament z
  let p := p₀.pkt
  have live := hz p lab

  have eq : peak x U F m w p = peak x U F m v p :=
    (e.audit w p).width.trans ((congrArg (· + _) ew).trans (e.audit v p).width.symm)
  obtain ⟨l,h,seen⟩ := e.sees r yg S p live
  have l' : (bare x U F m).roll.live v p :=
    (roll_live _ _).mpr (eq ▸ live.white)
  have sw := ((e.audit w p).floats l).swarm
  have sw' : Swarm (m.station U F) (peak x U F m w p) (port U F m v p).box :=
    eq.symm ▸ ((e.audit v p).floats l').swarm
  refine ⟨p,lab,pOne,S,l',e.ok sw',_,e.forms sw',?_⟩
  rw [Functor.map_comp,Category.assoc,commute u p S l l' h,← Category.assoc]
  exact ((seen _ (e.forms sw)).post _).trans
    (slip k live sw sw' (e.atOre p l) (er.symm ▸ e.atOre p l') (e.forms sw) (e.forms sw')
      _ (flip u p S l l' _ _ yg i).monic _)

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear
