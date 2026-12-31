module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Escort
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Resonance
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Loader

/-! # Synchronization on the two stages -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]

open scoped Ac

variable (h : Perch x U F G m)

abbrev Choir (x : Years K S) (U : UFrame I) := Bench.thread U (seats x)
abbrev Hall (x : Years K S) (U : UFrame I) := Bench.Thread.rooms U (seats x)

abbrev SX : Folio (x.machine m) Idle F := score h.ex U F m
abbrev SY : Folio (x.machine m) Idle G := score h.ey U G m
abbrev baseX : (Hall x U).Region := (SX h).base
abbrev baseY : (Hall x U).Region := (SY h).base

abbrev Reads := Shuttle.ReadsRaw (Stand.posGen h.ex U F m) h.j
abbrev mic (v : h.seed) := h.j.ob (h.run.obj v)
abbrev input (v : h.seed) : (SX h).seeds.Obj := (Shuttle.index v, 0)
abbrev soundX := (SX h).X F.cone .direct
abbrev soundY := (SY h).X G.cone .direct

structure Stile : Prop where
  X : Heard (SX h)
  Y : Heard (SY h)
  le : baseX h ≤ baseY h
  reads : Reads h

variable {h}

lemma Reads.at_input (d : Reads h) (v : h.seed) :
    ∃ l : mic h v ≅ soundX h (input h v),
      ∀ e : h.Edge v v,
        h.j.h.map (h.runEdge e) ≫ l.hom =
          l.hom ≫ Stand.mapGrain h.ex U F m v.grown v.grown e := by
  obtain ⟨d⟩ := d
  exact ⟨Graph.Rep.isoAt d (Shuttle.index v), fun e =>
    d.hom.naturality (i := Shuttle.index v) (j := Shuttle.index v) e⟩

lemma Stile.hush (d : Stile h) {s} (hs : Hush h.hedgeX s) : Hush h.hedgeY s :=
  (hs.and ((U.cls_le _ _).mp d.le)).mono fun _ k => k.1.mono k.2

variable {s : Bench.Setting U (seats x)} {w : s.Watts}
  {eX : Performance h.X (Choir x U)}
  {eY : Performance h.Y (Choir x U)}
  {a : Choir x U}

variable (h w eX eY) in
structure Duet (g : Mor a a) where
  d : Stile h
  oX : h.hedgeX.Open
  oY : h.hedgeY.Open
  p : Pipe w a (baseX h)
  r : Beats (Hall x U).tails eX a
  r' : Beats (Hall x U).tails eY a
  resX : Resonates (F := SX h) (L := F.cone) (m := .direct) p r g
  resY : Resonates (F := SY h) (L := G.cone) (m := .direct) p r' g

lemma Stile.duet [Rollout.Tools] (d : Stile h) (g : Mor a a)
    (e : AwardX (h := h) w eX) (f : AwardY (h := h) w eY) (ha : Bench.Thread.wt a = 1) :
    Nonempty (Duet h w eX eY g) := by
  obtain ⟨p⟩ := Pipe.exists_pipe w ha e.bank
  obtain ⟨r, hr⟩ := e.resonance p g d.X le_rfl
  obtain ⟨r', hr'⟩ := f.resonance p g d.Y d.le
  exact ⟨⟨d, e.opened.clear, f.opened.clear, p, r, r', hr, hr'⟩⟩

namespace Duet

variable {g : Mor a a} (d : Duet h w eX eY g)

abbrev xBuzz : Buzz (Hall x U).tails h.X := d.r.buzz g
abbrev yBuzz : Buzz (Hall x U).tails h.Y := d.r'.buzz g

lemma blip (c : Bool) (i j : (Hall x U).Region) :
    ∃ v : Blip (x.machine m).bench, Hush h.hedgeX v ∧
      s.arr v = d.p.tone (Beats.note g c) i j :=
  d.p.annual (F := SX h) _ le_rfl _ _

end Duet

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
