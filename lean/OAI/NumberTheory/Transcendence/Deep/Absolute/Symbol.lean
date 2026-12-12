module

public import OAI.NumberTheory.Transcendence.Deep.Integral.DLog
public import OAI.NumberTheory.Transcendence.Deep.Leading.GroupDlog
public import OAI.NumberTheory.Transcendence.Deep.TraySh.OmegaApply

/-! The degree-one class on U associated to log sections, in finite length.
Comparison with differentials. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

attribute [local implicit_reducible] Geom.id Geom.comp
attribute [local irreducible] CxSh.god CxSh.Arrow.rg
  TraySh.U TraySh.U.map TraySh.trunc TraySh.dlogClass

universe u v w
variable {S T : Site}
variable {P : PLRingSh S} {Q : PLRingSh T} {g : Geom T S}
variable {B : PLRing.{u,u}} {B' : PLRing.{v,v}} {d : PDBase B} {e : PDBase B'}
variable {c : PLRingSh.Chart B P} {c' : PLRingSh.Chart B' Q}

namespace PLRingSh.Map

variable {V : Site} {R : PLRingSh V} {g' : Geom V T}

abbrev symMap (a : P.Map Q g) : P.log.GRaw →* Q.log.GRaw :=
  a.log.gRawMap

lemma comp_symMap (a : P.Map Q g) (b : Q.Map R g') (x) :
    (b.comp a).symMap x = b.symMap (a.symMap x) :=
  PrelogSh.Map.comp_gRawMap_apply ..

lemma pre_symMap {P' : PLRingSh S} (a : P'.Hom P) (b : P.Map Q g) (x) :
    (b.pre a).symMap x = b.symMap (a.symMap x) :=
  comp_symMap a b x

lemma post_symMap {Q' : PLRingSh T} (a : P.Map Q g) (b : Q.Hom Q') (x) :
    (a.post b).symMap x = b.symMap (a.symMap x) :=
  comp_symMap a b x

lemma sym_global (a : P.Map Q g) {x} (hx : P.log.gGlobal x) :
    Q.log.gGlobal (a.symMap x) :=
  a.log.global_gRawMap hx

end PLRingSh.Map

namespace PLRingSh.Chart.Valid

variable (hc : c.Valid d) (hc' : c'.Valid e)
variable {x : P.log.GRaw} {L K : ℕ}

def symbol (L : ℕ) (x : P.log.GRaw) : (hc.univ L).cdga.cx.Rsections.H 1 :=
  (hc.univ L).dlogClass (hc.level L) ((hc.residue L).symMap x)

lemma send_symbol {A : TraySh T} (u : TraySh.Map g (hc.univ L) A) (h : A.At K)
    {r} (eqn : u.res.pre (hc.residue L) = r) (hx : P.log.gGlobal x) :
    u.cdga.cx.rg.H 1 (hc.symbol L x) = A.dlogClass h (r.symMap x) := by
  rw [← eqn, Map.pre_symMap]
  exact u.dlogClass _ _ ((hc.residue _).sym_global hx)

lemma map_symbol (l : (K : ℕ∞) ≤ L) {φ} (m : d.Map e φ) (p : P.Map Q g)
    (w : c.post p = c'.pre φ) (hx : P.log.gGlobal x) :
    (hc.map hc' l m p w).cdga.cx.rg.H 1 (hc.symbol L x) = hc'.symbol K (p.symMap x) := by
  rw [hc.send_symbol _ (hc'.level K) (hc.map_residue ..) hx, Map.post_symMap, symbol]

lemma eval_symbol {A : TraySh T} (b : TraySh.Chart d.tray A) (r : P.Map A.res g)
    (w : c.post r = b.source.post A.red) (hx : P.log.gGlobal x) :
    (hc.eval L b r w).cdga.cx.rg.H 1 (hc.symbol L x) =
      (A.plus L).dlogClass (A.plus_level L) ((A.plusBase L).res.symMap (r.symMap x)) := by
  rw [hc.send_symbol _ (A.plus_level L) (hc.eval_residue ..) hx, Map.post_symMap]

end PLRingSh.Chart.Valid

namespace Diff

variable {Z : PLRing.{w,w}} {t : B.Hom Z} {D : Diff Z.log}

lemma AllowsBase.symbol (h : D.AllowsBase t) (d : PDBase B) (y : Z.log.G) :
    (h.tray d).gDLog (.ofMul ((h.incl d).log.gMap y)) = D.gDlog₁ y := by
  obtain ⟨m,n,rfl⟩ := Z.log.ι_surj y
  rw [map_div, Prelog.Hom.gMap_ι, Prelog.Hom.gMap_ι, ofMul_div, map_sub,
    Tray.gDLog_ι, Tray.gDLog_ι, gDlog₁_div, gDlog₁_ι, gDlog₁_ι]; rfl

end Diff

open PLRingSh.Map

namespace TraySh

variable {A : TraySh S} {D : TraySh T}

lemma Map.symbol_of_global (u : Map g A D) {L : ℕ} (h : D.At L)
    {y} (hy : A.src.log.gGlobal y)
    (s : A.cdga.cx.globalCx.E 1)
    (hs : A.cdga.cx.globalCx.Cycle s)
    (w : ∀ p, (A.cdga.cx.sectionEval (Sh.const S Unit) p ()).f 1 s =
      (A.stalk p).gDLog (.ofMul (y p))) :
    D.dlogClass h (u.res.symMap (A.red.symMap y)) =
      u.cdga.cx.rg.H 1 (A.cdga.cx.intoRsections.H 1 (A.cdga.cx.globalCx.cl s)) := by
  rw [← pre_symMap, u.res_red, post_symMap, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← CxSh.Arrow.intoRsections, Cx.Hom.H_cl _ hs]
  refine D.dlogClass_of_global h (u.src.sym_global hy) (u.cdga.cx.global.f 1 s) (fun p => ?_)
  change ((u.cdga.cx.app p).f 1) ((A.cdga.cx.sectionEval _ (g p) ()).f 1 s) = _
  rw [w]
  exact ((u.app p).gDLog_natural _).symm

end TraySh

namespace DiffSh

attribute [local irreducible] CxSh.sectionCx

section
variable {R : RingSh S} {U : PrelogSh R}

/-- The log class of a groupified section. -/
def symbol (D : DiffSh U) {y} (hy : U.gGlobal y) :
    D.cdga.cx.Rsections.H 1 :=
  D.cdga.cx.intoRsections.H 1 (D.cdga.cx.globalCx.cl (D.gDlog₁ hy))
end

namespace AllowsBase

variable {D : DiffSh P.log} {y} (hy : P.log.gGlobal y)

lemma symbol_map (h : D.AllowsBase c) (d : PDBase B)
    {A : TraySh T} (u : TraySh.Map g (h.tray d) A) {L : ℕ} (ha : A.At L) :
    A.dlogClass ha (u.res.symMap ((h.drop d).symMap y)) =
      u.cdga.cx.rg.H 1 (D.symbol hy) := by
  rw [drop, post_symMap]
  exact u.symbol_of_global ha ((h.incl d).sym_global hy)
    _ (D.cycle_gDlog₁ hy) (fun p => (D.gDlog₁_eval hy p).trans
      ((h p).symbol d (y p)).symm)

lemma fine_symbol (h : D.AllowsBase c) (d : PDBase B) (hf : d.π = 0) (L : ℕ) :
    (h.fine d hf L).cdga.cx.rg.H 1 ((c.valid_zero d hf).symbol L y) =
      ((h.tray d).toTrunc L).cdga.cx.rg.H 1 (D.symbol hy) := by
  rw [(c.valid_zero d hf).send_symbol _ ((h.tray d).trunc_level L)
    (h.fine_residue d hf) hy, post_symMap]
  exact symbol_map hy h d _ _

end AllowsBase
end DiffSh

end OAI.NumberTheory.Transcendence
