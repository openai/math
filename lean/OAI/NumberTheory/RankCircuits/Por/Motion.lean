/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Vanes
public import OAI.NumberTheory.RankCircuits.Por.ConcertLens

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

omit [PlaceAPI] in
lemma Bridge.passes {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj} {P : Board G}
    {a : Body P X} {b : Body P Y} {u : X ⟶ₕ Y} {ha : a.Ready} {hb : b.Ready}
    (g : Bridge a b u) : (a.car ha).Passes (b.car hb) u :=
  ⟨g.epi,fun h => g.seen h⟩

namespace Take
variable (t : Take F ξ ε) (S : Stage F ξ ε r)
    {a : Slot} {i : ℤ} {h : ℝˢ}

def winter (t : Take F ξ ε) :
    Cold (F.ret y₀) (fun s w => F.move s w y₀) ξ ε t.mod where
  car p := t.base p
  law := t.law
  center := t.center
  res p q i l := (t.cold_res p q i l).passes
  motion {s} p w x k := by
    have m := t.runs p k 0
    rw [t.wave_eq,angle,div_mul_cancel₀ _ (by trop [t.e])] at m
    have e : lin (x,0) = fun v => x*v.1 := by ext; simp [lin]
    exact e ▸ m


def summer (t : Take F ξ ε) (S : Stage F ξ ε r) : Hot t.winter r where
  vane := ⟨S.hall.law,t.projects S⟩
  sector := S.sector
  bar := t.flute S
  bar_law := t.flute_law S
  specialize := t.relabel S
  bar_res p q H l := (S.bar_res p q l H).passes
  bar_cut p H K l := (S.bar_cut p H K l).passes

  lens p q l := (S.lens p q l).car (Stage.Concert.lens (t.concert S) p q l)
  lens_law p q l := ((S.lens p q l).law_eq _).symm.trans
    (Stage.Concert.lens_law (t.concert S) t.narrow p q l)
  lo p q l H f e := (S.lo p q l H f e).passes
  hi p q l H f e := (S.hi p q l H f e).passes
  focus p q l p' q' x y := (S.focus p q l p' q' x y).passes

  chamber W H := (S.rect W H).car (t.concert S W H)
  chamber_law W H := ((S.rect W H).law_eq _).symm.trans
    (Stage.Concert.rect_law (t.concert S) W H)
  panel W H := (S.rect W H).base_seen _
  shutter p D W H fit u e := (S.bar_shutter W H p fit D u e).passes
  trim W H X Y x y := (S.trim W H X Y x y).passes


def table : Table (F.ret y₀) (fun s w => F.move s w y₀) ξ ε t.mod where
  cold := t.winter
  hot _ good well := t.summer (t.stage good well)

end Take

open Filter

/-- All angles simultaneously at sufficiently slow sector width and then
sufficiently slow tangent scale. -/
theorem motion [SQ.Passage] [SQ.PassagePlus]
    (bright : Bright z) (lit : F.Lit) (pulse : F.Pulse) :
    ∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, ∃ m,
      Nonempty (Table (F.ret y₀) (fun s w => F.move s w y₀) ξ ε m) :=
  (Oath.take ⟨bright,pulse,lit⟩).mono fun _ h => h.mono fun _ t => ⟨_,⟨t.table⟩⟩
