module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Backstage
public import OAI.NumberTheory.Langlands.Low.System
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame.Dual
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Reindex
import OAI.NumberTheory.Langlands.ShowroomReverse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage.Light

/-! # Producing the theater from a passive system -/

namespace OAI.NumberTheory.Langlands.Low

open scoped Ac
open ArithmeticShtukas Display Showroom

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
  {I M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I}

omit [Blend] in
private lemma frame_dual {A : System B .standard} [LengthComplete A.C]
    (H : Church U (fun _ => A)) [LengthComplete H.C] : H.frame.Dual := by
  intro d X Y p q
  refine Eq.trans ?_ (H.stitch_dualBox p q)
  refine congrArg H.stitch (funext fun i => ?_)
  change ((eval _ d).map (aid _)).push _ = _
  rw [AF.map_aid,Mor.aid_push]
  rfl

private lemma back_double {Dpy : Rig S a U} (hc : Dpy.ambient.Clear)
    {R : Stage B} {G : Stage (a.g.brew fun _ => B)}
    {H : Stage (U.brew fun _ => a.g.brew fun _ => B)}
    (g : Draft R a.g G) (h : Draft G U H)
    (hg : g.frame.Dual) (hh : h.frame.Dual) :
    (Draft.double hc g h).Dual := by
  intro d X Y p q
  refine Eq.trans ?_ (Frame.Dual.restrict (hh.seq hg) hc p q)
  simp only [Draft.proj_mul]
  rfl


open Filter Topology in
omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] in
private lemma ci (a : Band D) : a.g.CI := by
  have t : Tendsto (fun x => D.val x - a.c) a.g.f (𝓝[>] 0) := by
    have u := D.sample _ a.pos
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sub_self] using! (tendsto_nhds_of_tendsto_nhdsWithin u).sub_const a.c
    · exact (u.eventually self_mem_nhdsWithin).mono (fun _ h => sub_pos.mpr h)
  exact ⟨⟨_,tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp t)⟩⟩

variable [ChurchAPI] {P : Pod B D}

private lemma exists_scene [U.CI] (A : System B .standard) [LengthComplete A.C]
    {Dpy : Rig S a U} (hd : Dpy.Holds P) :
    ∃ T : Scene Dpy A.stage, T.Back := by
  have := ci a
  let g := church a.g (fun _ => A)
  let h := church U (fun _ => g.toSystem)
  let e := church U (fun _ => A)
  have := g.complete
  have := h.complete
  have := e.complete
  have hc := clear_ambient hd
  exact ⟨Draft.scene hc g.draft h.draft e.draft, A.back,
    h.back.restrict hc, e.back,
    Frame.Dual.back _ _ _ (frame_dual e),
    Frame.Dual.back _ _ _ (back_double hc _ _ (frame_dual g) (frame_dual h))⟩

public theorem System.produce (A : System B .standard) [LengthComplete A.C]
    {L : Slide S a} (h : L.Valid P) :
    ∃ T : Theater L A.stage, T.Back := by
  choose sc k using fun (I : Type) (U : UFrame I) [U.CI] => exists_scene A (h.holds U)
  exact ⟨⟨A.bright,sc _⟩,A.back,k _⟩

end OAI.NumberTheory.Langlands.Low

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage.Bright

open Low Display

variable [Wires.ExtensionKit.{0,0}] {B : Cloud} [B.Central] {R : Stage B}

private lemma as_system (g : R.Bright) :
    ∃ (A : System B .standard) (_ : LengthComplete A.C), A.stage = R := by
  have e : g.candle.door = R.door := by
    have ext {x y : Door B R.F} (h : @x.Pair = @y.Pair) : x = y := by
      cases x; cases y; cases h; rfl
    refine ext ?_
    funext d hd X u p
    exact propext ⟨by rintro rfl; exact (g.full hd u).pair, fun h => h.cut⟩
  exact ⟨{ C := R.C, F := R.F, light := g.candle }, R.complete,
    congrArg (fun x => { R with door := x }) e⟩

public lemma back (g : R.Bright) : R.Back := by
  obtain ⟨A,h,rfl⟩ := as_system g
  exact A.back

variable [Serre.Available.{0}] [Brew] [Blend] [ChurchAPI]
  {M : Type} {D : DiskChart} {V : UFrame M} {S : Slots B D V}
  {a : Band D} {P : Pod B D}

public theorem produce (g : R.Bright) {L : Slide S a} (h : L.Valid P) :
    ∃ T : Theater L R, T.Back := by
  obtain ⟨A,k,rfl⟩ := as_system g
  exact A.produce h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage.Bright
