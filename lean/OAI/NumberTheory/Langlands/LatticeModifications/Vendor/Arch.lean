module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Direct
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorVault

/-!
# Signed multiplication on the bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor

open scoped Ac
open Filter

open Supply Dust

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {L : Lens e U e'}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Tray}
  {G : TFun K B.N} {G' : ∀ i, TFun K (B' i).N}
  (s : L.From G G')
  (d : Chart (E.mill T) G) (d' : ∀ i, Chart (E.mill T) (G' i))

variable {s d d'}

abbrev term {c : Cell Badge} (p : Page s d d' c.A) :
    L.Cross (d.mill.term c.A c.G) (fun i => (d' i).mill.term c.A c.G) :=
  L.tensor p.v (s.cross ((E.mill T).car c.G))

lemma term_down {c : Cell Badge} (p : Page s d d' c.A) :
    L.Pas (s.cross ((E.mill T).term c.A c.G)) (term (c := c) p)
      (d.term c.A c.G).down (fun i => ((d' i).term c.A c.G).down) :=
  (s.mul _ _).inv.seq (p.down.wr _)

lemma term_up {c : Cell Badge} (p : Page s d d' c.A) :
    L.Pas (term (c := c) p) (s.cross ((E.mill T).term c.A c.G))
      (d.term c.A c.G).up (fun i => ((d' i).term c.A c.G).up) :=
  (p.up.wr _).seq (s.mul ..)

variable (s d d')

structure Arch (c : Cell Badge) where
  page : Page s d d' c.A
  col : Shaft s d d' c
  direct : L.Direct (fun _ : Bits c.G => term (c := c) page) col.v
  face : Face col

variable {s d d'} {c : Cell Badge} {ζ : E.Glaze}

lemma Match.arch (m : Match s d d' ζ) (hc : c.Fits T.badges) : Nonempty (Arch s d d' c) := by
  obtain ⟨p⟩ := m.page hc.sub
  obtain ⟨x, hx⟩ := Lens.Closed.direct m.closed (fun _ : Bits c.G => term (c := c) p)
  let col : Shaft s d d' c := ⟨x,
    hx.down s (fun _ => term_down (c := c) p), hx.up s (fun _ => term_up (c := c) p)⟩
  obtain ⟨f⟩ := m.face col hc
  exact ⟨p, col, hx, f⟩

lemma interchange {W X Y Z : B.N} {W' X' Y' Z' : ∀ i, (B' i).N}
    (w : L.Cross W W') (x : L.Cross X X') (y : L.Cross Y Y') (z : L.Cross Z Z') :
    L.Pas (L.tensor (L.tensor w x) (L.tensor y z)) (L.tensor (L.tensor w y) (L.tensor x z))
      (tInterchange ..).hom (fun _ => (tInterchange ..).hom) :=
  (L.assoc ..).seq ((((L.assoc_inv ..).seq
    (((L.braid ..).wr z).seq (L.assoc ..))).wl w).seq (L.assoc_inv ..))

namespace Arch

variable {c₁ c₂ : Cell Badge}
  (a : Arch s d d' c)
  (a₁ : Arch s d d' c₁) (a₂ : Arch s d d' c₂)

abbrev wire := a.face.v

lemma stow : L.Pas a.wire (s.cross _) (d.stow c) (fun i => (d' i).stow c) :=
  a.face.inc.seq a.col.up

lemma draw : L.Pas (s.cross _) a.wire (d.draw c) (fun i => (d' i).draw c) :=
  a.col.down.seq a.face.retract

abbrev termWire := term (c := c) a.page

lemma coord (j : Bits c.G) : L.Pas a.wire a.termWire
    (d.weave.coord c j) (fun i => (d' i).weave.coord c j) :=
  a.face.inc.seq (a.direct.proj j)

lemma base_mul : L.Pas (L.tensor a₁.page.v a₂.page.v) a.page.v
    (d.book.mul ..) (fun i => (d' i).book.mul ..) :=
  (a₁.page.up.tensor a₂.page.up).seq
    (((s.mul _ _).seq (s.map ((E.mill T).b.mul c₁.A c₂.A c.A))).seq a.page.down)

lemma term_mul : L.Pas (L.tensor a₁.termWire a₂.termWire) a.termWire
    (d.mill.mul c₁ c₂ c) (fun i => (d' i).mill.mul c₁ c₂ c) :=
  (interchange ..).seq ((a.base_mul a₁ a₂).tensor
    ((s.mul _ _).seq (s.map ((E.mill T).r.book.mul c₁.G c₂.G c.G))))

lemma mult : L.Pas (L.tensor a₁.wire a₂.wire) a.wire
    (d.weave.mult c₁ c₂ c) (fun i => (d' i).weave.mult c₁ c₂ c) :=
  (a.direct.lift (fun j => ((a₁.coord (j.res _)).tensor (a₂.coord (j.res _))).seq
    (a.term_mul a₁ a₂))).seq a.face.retract

lemma ordinary {A} (a : Arch s d d' ⟨A, ∅⟩) :
    L.Pas a.page.v a.wire (d.weave.ordinary A) (fun i => (d' i).weave.ordinary A) :=
  (a.direct.lift (fun _ => (L.runit_inv _).seq
    ((s.unit.seq (s.map (E.mill T).r.book.unit)).wl _))).seq a.face.retract

lemma plain {A} (a : Arch s d d' ⟨A, ∅⟩) :
    L.Pas (s.cross _) a.wire (d.π A ≫ₐ d.weave.ordinary A)
      (fun i => (d' i).π A ≫ₐ (d' i).weave.ordinary A) :=
  a.page.down.seq a.ordinary

lemma unit (a : Arch s d d' ⟨∅, ∅⟩) :
    L.Pas L.unit a.wire (d.book.unit ≫ₐ d.weave.ordinary ∅)
      (fun i => (d' i).book.unit ≫ₐ (d' i).weave.ordinary ∅) :=
  (((s.unit.seq (s.map (E.mill T).b.unit)).seq a.page.down).seq a.ordinary)

end Arch
end OAI.NumberTheory.Langlands.LatticeModifications.Vendor
