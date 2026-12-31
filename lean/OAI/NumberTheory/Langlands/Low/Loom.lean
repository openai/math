module

public import OAI.NumberTheory.Langlands.Low.Brew
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Looms for passive windows

At any width, the stepped gear (saturated at this width) works for the
limiting observations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open scoped Ac
open Filter LatticeModifications

variable [Wires.ExtensionKit.{0,0}]

namespace System

variable {B : Cloud} [B.Central] {u} (A : System B u)
variable {d : ℝ} (hd : 0 < d)

/-- Observe in this window. -/
abbrev eye (hd : 0 < d) : Mirror.Gear := gear A.F (u.pos hd)

/-- Saturate at this width only. -/
@[instance_reducible] def filled (hd : 0 < d) : Mirror.Gear where
  N := _
  C := A.C
  g := (A.eye hd).g.fill

/-- Saturation map. -/
@[instance_reducible] def entry (hd : 0 < d) : TFun B.N (A.filled hd).N :=
  (A.eye hd).g.quiet.stored.into

theorem full : (A.filled hd).c.ev.Full :=
  (A.eye hd).g.fill_full

theorem faithful : (A.filled hd).c.ev.Faithful :=
  (A.eye hd).g.fill_faithful

theorem entry_mul (X Y : B.N) :
    (A.filled hd).c.ev.map ((A.entry hd).mul X Y).hom = aid _ :=
  (A.filled hd).c.ev.map_aid _

/-- Link from even the saturated passive window. -/
def socket (hd : 0 < d) :
    Link ((A.filled hd).c.port.pull (A.entry hd)) (B.R.port hd) (B.R.controller d) where
  e := {
    toHom := (A.light.link hd).e.toHom
    app_cyl Y X p := by
      change A.light.cut hd (((A.filled hd).c.port.pull (A.entry hd)).cyl Y _) = _
      erw [Porthole.pull_cyl, entry_mul, Mor.aid_push]
      exact A.light.cut_wr hd p Y
    rk_app p := A.light.len_cut_div hd p
  }
  free := (A.light.link hd).free
  replica := (A.light.link hd).replica

end System

namespace Church

variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : I → Cloud} [∀ i, (B i).Central]
variable {u : I → Units} {A : ∀ i, System (B i) (u i)} (L : Church U A)
variable {d : ℝ}

/-- Stepped observation at one width. -/
@[instance_reducible] def loom (hd : 0 < d) :
    Mirror.Loom U (fun i => (A i).eye hd) where
  P := U.spoolSub B
  mem X := by
    rintro ⟨b, h⟩
    exact ⟨b, h.mono fun i hi => ((A i).light.rank_eq _).symm.trans_le hi⟩
  H := L.filled hd
  e := L.entry hd
  knit _ := L.stitch
  onto _ := L.onto
  tail {X Y} h := by
    obtain ⟨e⟩ := L.tail d X Y h
    exact ⟨(L.full hd).preimageIso (L.faithful hd) e⟩
  rank X := by
    change Tendsto _ U.f (nhds (Low.rank L.F X))
    rw [L.light.rank_eq]
    exact (U.tendsto_brew_rank B X).congr (fun i => ((A i).light.rank_eq _).symm)
  size X s := by
    change Tendsto _ U.f (nhds ((len L.C).sb (L.stitch s) / d))
    erw [← L.light.len_cut hd, L.cut_stitch]
    refine ((U.bsub_len B d X _).div_const d).congr ?_
    exact fun i => (A i).light.len_cut_div hd _
  sup X s t := by
    apply L.light.cut_injective hd
    erw [L.light.cut_sup, L.cut_stitch, L.cut_stitch, L.cut_stitch, ← U.bsub_sup]
    exact congrArg _ (funext fun i => (A i).light.cut_sup hd _ _)
  map {X Y} α s := by
    apply L.light.cut_injective hd
    refine (L.light.cut_push hd α _).trans ?_
    erw [L.cut_stitch, L.cut_stitch, ← U.bedge_map, ← U.bsub_push]
    exact congrArg _ (funext fun i =>
      ((A i).light.cut_push hd ((U.pass B i).map α) _).symm)
  wr X s Y := by
    erw [Palet.map, System.entry_mul, Mor.aid_push]
    apply L.light.cut_injective hd
    symm
    refine (L.light.cut_wr hd _ Y).trans ?_
    erw [L.cut_stitch, L.cut_stitch, ← U.bsub_cyl]
    exact congrArg _ (funext fun i => ((A i).light.cut_wr hd _ _).symm)

theorem loom_full (hd : 0 < d) : (L.loom hd).H.c.ev.Full := L.full hd

theorem loom_faithful (hd : 0 < d) : (L.loom hd).H.c.ev.Faithful := L.faithful hd

/-- The saturated loom sees exactly the empty-support cuts. -/
def loomLink (hd : 0 < d) :
    Link ((L.loom hd).H.c.port.pull (L.loom hd).e)
      ((U.brew B).R.port hd) ((U.brew B).R.controller d) :=
  L.socket hd

theorem knit (hd : 0 < d) (X) (s : RawCut U A d X) :
    (L.loomLink hd).e.sb ((L.loom hd).knit X s) =
      U.bsub B d X (fun i => (A i).light.cut hd (s i)) :=
  L.cut_stitch hd s

end Church
end OAI.NumberTheory.Langlands.Low
