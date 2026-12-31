module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.Slipstream
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Catalog

/-!
# Winter instrumentation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

namespace Glacier
variable (g : Glacier H r)

open Probe _root_.CategoryTheory
variable {d : A → ℕ}

def sealed (w : Staff H.st.U v d r.patch) (k : Post M) :
    Staff H.st.U v d r.patch where
  tile z := (w.tile z).mul k
  line x y f := (w.line x y f).wr k
  id x := by
    filter_upwards [w.id x] with _ e
    unfold Link.wr
    rw [e,Mat.wr_id]
    rfl
  comp x y z f h := by
    filter_upwards [w.comp x y z f h] with _ e
    unfold Link.wr
    rw [e,Mat.wr_seq]
  clear x y f := (w.clear x y f).mono fun _ e => Banked.wr e _

/-- One dial. Footprint in the first inventory, disjoint from grain words. -/
structure Float (v : Viewer M) (d : A → ℕ) (s : Set (A → ℚ)) where
  w : Staff H.st.U v d s
  h : I → Tokens
  float z : Air H.st (w.tile z) h (A.extend z.level)
  patch : Patch H.st h
  inc : Inside H.st h g.G
  fresh x : H.Grown x → Apart H.st x.w h

set_option backward.isDefEq.respectTransparency.types false in
structure Mast (v : Viewer M) (d : A → ℕ) where
  t : Terminal H
  later : g.Later
  p : g.Float v d r.patch
  o : g.Float v d polar.set
  sep : Apart H.st p.h o.h
  bright : Bright H.st v
  bank : PIT.Region M
  supply : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (bank i)
  disj : ∀ᶠ i in H.st.U.f, Disjoint (H.region i) (bank i)

namespace Mast

variable {g}
variable (m : g.Mast v d)

abbrev dawn := m.o.w
abbrev screen := sealed (H:=H) m.p.w m.t.stamp.batch

def test : SubLine d r.patch ⊕ Stops r → Post M :=
  Sum.elim m.screen.tile (fun i => (g.showUp m.t m.later i).query)

variable {x : Grain M.N}

include g in
lemma support (y : A → ℚ) : H.st.F.supports (A.extend y) :=
  fun _ h => A.supports_extend _ _ fun k => h (g.sub k)

lemma tileP (z) :
    Cargo H.st (m.screen.tile z) m.p.h (dues m.t.stamp.text) (A.extend z.level)
      (H.st.unit m.t.stamp.mark) := by
  have c := ((m.p.float z).cargo (support (g:=g) _)).bare_mul
    (m.t.even.post (dues m.t.stamp.text))
  rw [zero_add] at c
  exact c

lemma tileR (z) :
    Cargo H.st (m.dawn.tile z) m.o.h 0 0 :=
  ((m.o.float z).cargo (support (g:=g) _)).down (Face.extend_nonneg z.2)

lemma withR {x h δ z} (a : Cargo H.st x h δ z)
    (fresh : Apart H.st h m.o.h) (y) :
    Cargo H.st (x.mul (m.dawn.tile y)) (cup h m.o.h) δ z := by
  have c := a.mul (m.tileR y) fresh
  rwa [add_zero,add_zero] at c

lemma behind {h} (a : Patch H.st h) :
    H.st.Before h m.t.stamp.text := m.t.final.2 _ a.1 a.2

lemma onScreen {x h y} (a : Cargo H.st x h 0 y) (dj : Apart H.st h m.p.h)
    (z) (lo : 0 ≤ y + A.extend (Probe.SubLine.level z)) :
    Young H.st (x.mul (m.screen.tile z)) (cup h m.p.h) m.t.stamp := by
  have c := a.mul (m.tileP z) dj
  rw [zero_add] at c
  exact ⟨m.t.final.1,c.down lo,m.behind c.patch⟩

lemma solo (a : H.Grown x) (z) (lo : 0 ≤ x.width + A.extend (Probe.SubLine.level z)) :
    Young H.st ((slot M x).mul (m.screen.tile z)) (cup x.w m.p.h) m.t.stamp :=
  m.onScreen (pack a) (m.p.fresh _ a) z lo

lemma joint (a : H.Grown x) (y z) (lo : 0 ≤ x.width + A.extend (Probe.SubLine.level z)) :
    Young H.st (((slot M x).mul (m.dawn.tile y)).mul (m.screen.tile z))
      (cup (cup x.w m.o.h) m.p.h) m.t.stamp :=
  m.onScreen (m.withR (pack a) (m.o.fresh _ a) y) ((m.p.fresh _ a).pair m.sep.symm) z lo

variable {p : g.Port}

lemma atPort (a : p.Carries x) (z) :
    Cargo H.st ((slot M x).mul (m.dawn.tile z)) (cup (p.cut x).w m.o.h) p.debt 0 :=
  m.withR (a.pack p) (m.o.fresh _ (a.grown p)) z

lemma hull (a : p.Carries x) :
    Inside H.st (cup (p.cut x).w m.o.h) (cup g.G p.P) :=
  (p.basin a.wide).pair (m.o.inc.trans .left)

lemma echo (i : p.Visit) (a : p.Carries x) (z) :
    Young H.st (((slot M x).mul (m.dawn.tile z)).mul i.query)
      (cup (p.cut x).w m.o.h) i.stamp :=
  i.young (m.atPort a z) (m.hull a)

lemma bound (x) (i) :
    Quilt.Clear H.st.U v ((inputs H.region g.s.inv m.dawn x).mul (m.test i)) := by
  rcases x with ⟨⟨x,a⟩,o⟩
  rcases i with z|i
  · have lo := (g.white_seed a _ z.2.1).nonneg
    cases o with
    | none => exact (m.solo (g.s.good _ a) z lo).clear m.bright
    | some y => exact (m.joint (g.s.good _ a) y z lo).clear m.bright
  · let u := g.showUp m.t m.later i
    cases o with
    | none => exact (u.on ((g.pier i).seed a)).clear m.bright
    | some y => exact (m.echo u ((g.pier i).seed a) y).clear m.bright

lemma dawnAir : Air H.st (m.dawn.tile (central d)) m.o.h 0 := by
  rw [← map_zero (A.extend (R:=ℚ))]
  exact m.o.float _

lemma pin (x : g.s.yard v) (i) :
    Filler.Context H.st (m.dawn.tile (central d)) ((place x).mul (m.test i)) := by
  rcases i with z|i
  · have a := g.s.good _ x.grown
    exact (m.solo a z (g.white_seed x.grown _ z.2.1).nonneg).context m.dawnAir
      ((m.o.fresh _ a).pair m.sep).symm (m.behind m.o.patch)
  · let u := g.showUp m.t m.later i
    have a := (g.pier i).seed x.grown
    exact (u.on a).context m.dawnAir (m.o.fresh _ (a.grown _)).symm
      (u.fits m.o.patch (m.o.inc.trans .left))

end Mast
end Glacier
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
