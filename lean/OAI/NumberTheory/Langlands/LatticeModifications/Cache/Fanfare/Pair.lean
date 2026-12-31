module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Concert
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Tremor
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Chime

/-! # Hot ringing and clarity for both endpoints -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M}

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

abbrev atS (t : Trolley h M) := t.rack.SAt

namespace Loud

variable (n : Loud t)

include n

lemma fitS (p) : Nonempty ((atS t p).pre h.j ≅ t.hull.SAt p) := by
  unfold atS Rack.SAt
  rw [Nick.pre_post]
  exact n.realizes.S.map fun e => Nick.postIso e _

lemma clearS' {v p v' p'} (k : t.HotX v p) (k' : t.HotX v' p') :
    Clear ((atS t p).eval (mic h v)) ((atS t p').eval (mic h v')) := by
  obtain ⟨i⟩ := n.fitS p
  obtain ⟨j⟩ := n.fitS p'
  exact (n.clearS v p v' p' k k').iso (hit i _) (hit j _)

lemma clearT' (v v') {q} (k : t.HotY q) :
    Clear ((t.rack.T q).eval (mic h v)) ((t.rack.T q).eval (mic h v')) := by
  obtain ⟨i⟩ := n.realizes.T q k
  exact (n.clearT v v' q k).iso (hit i _) (hit i _)

end Loud

namespace Duet

variable {s : Bench.Setting U (seats x)} {w : s.Watts}
  {eX : Performance h.X (Choir x U)}
  {eY : Performance h.Y (Choir x U)}
  {a : Choir x U}
variable {g : Mor a a} (d : Duet h w eX eY g)
  (n : Loud t) [U.CI]

include n

omit n [Serre.Available.{0}] in
private lemma count (S : Store) [DirectedStore S] : CountableInterFilter S.tails := inferInstance

lemma ringsS [Rollout.Tools] {v p} (k : t.HotX v p) :
    (atS t p).Both (fun f => d.xBuzz.flit.Rings d.yBuzz.flit f.h (mic h v)) := by
  have : CountableInterFilter (Hall x U).tails := count _
  obtain ⟨b⟩ := n.voucher
  obtain ⟨fit⟩ := n.fitS p
  obtain ⟨l, hl⟩ := d.d.reads.at_input v
  let land := b.Y v p k
  let y : (SY h).seeds.Obj := (⟨_, land.here⟩, 0)
  refine tremor (y := soundY h y) _ _ fit l land.iso (n.pealS v p k) ?_
  filter_upwards [d.resX (input h v), d.resY y] with i kx ky
  filter_upwards [kx, ky] with j kx ky
  intro c
  obtain ⟨z, hz, ht⟩ := d.blip c i j
  let e : h.Edge v v := hz.sound d.oX _
  refine ⟨h.runEdge e, ?_, ?_⟩
  · erw [kx c z hz d.oX ht]
    exact hl e
  · erw [ky c z (d.d.hush hz) d.oY ht]
    exact chimeY b hz d.oX k (d.d.hush hz) d.oY

lemma ringsT (v) {p} (k : t.HotY p) :
    (t.rack.T p).Both (fun f => d.xBuzz.flit.Rings d.xBuzz.flit f.h (mic h v)) := by
  have : CountableInterFilter (Hall x U).tails := count _
  obtain ⟨b⟩ := n.voucher
  obtain ⟨fit⟩ := n.realizes.T p k
  obtain ⟨l, hl⟩ := d.d.reads.at_input v
  let land := b.X v p k
  let y : (SX h).seeds.Obj := (⟨_, land.here⟩, 0)
  refine tremor (y := soundX h y) _ _ fit l land.iso (n.pealT v p k) ?_
  filter_upwards [d.resX (input h v), d.resX y] with i kx ky
  filter_upwards [kx, ky] with j kx ky
  intro c
  obtain ⟨z, hz, ht⟩ := d.blip c i j
  let e : h.Edge v v := hz.sound d.oX _
  refine ⟨h.runEdge e, ?_, ?_⟩
  · erw [kx c z hz d.oX ht]
    exact hl e
  · erw [ky c z hz d.oX ht]
    exact chimeX b hz d.oX k

end Duet

end

lemma inhabited_tails (S : Store) : S.tails.NeBot := inferInstance

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
