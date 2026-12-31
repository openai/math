module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Icing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Dew

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp Canal _root_.Filter

variable {A : Ordnance S} {σ : Type} [Finite σ] {E : A.Edition σ} {j : ℕ}

lemma read_dew {u v : Reed S} {X : A.Cell u.layer} {Y : A.Cell v.layer}
    {p : Scan A.D u} {q : Scan A.D v} {f : v.Map u} (e : f.Reads q p)
    {a : X.Arrow Y} (h : a.Tracks f) :
    a.layer.reed.Reads (dew q) (dew p) := by
  intro C _ i d
  apply u.dry_injective
  rw [dry_pick]
  change u.openDry.app (a.layer.sp.app _) = _
  rw [← comp_app,h,comp_app]
  change f.f.app (v.dry _) = _
  rw [dry_pick]
  exact e i d

section
variable {N : Node R.k} {O : Layer S} {X : A.Cell O}

structure Slice (w : Window N (E.q X)) (j : ℕ) where
  script : (E.q X).desk.Script
  k : N.K
  pay : w.Matches script j k

abbrev Slice.tray {w : Window N (E.q X)} (s : Slice w j) : Tray E X :=
  ⟨_,w,s.k,s.script⟩
end

variable [ReelBase R] {i : R.I} {a l : ℕ}

-- abbreviations for unit years
abbrev pick (y : Years S a l) (i : R.I) {D : Setting R} (x : D.Dye Unit) :=
  dew (y.2.1.light i x)


variable {N : Node.Tower R.k (Years S a l)} (C : Annual E i Unit N)
    [C.city.Flourishes]
    {b d : Years S a l} {X : (C.z b).cells} {Y : (C.z d).cells}
    (f : C.city.Move (a := b) (b := d) X Y)
    (s : Slice ((C.z b).win X) j)

def raise : Slice ((C.z d).win Y) j where
  script := f.script s.script
  k := (N.step f.le).kPull s.k
  pay := s.pay.along f.along f.nice f.good (C.city.healthy Y)

variable [Subsingleton R.I] [GlowAPI R] {x y : A.D.Dye Unit}
    (hx : b.2.1.Clear x) (hy : d.2.1.Clear y)
    (g : y.Reads 1 0 some x (R.keystone b.val.t))

include hx hy g

lemma straight_raise :
    Straight (pick b i x) (pick d i y) .id s.tray (raise C f s).tray := by
  obtain ⟨_,e,A,h,rfl⟩ := f
  let m := C.cabinet.move e A h
  exact (send (a := A) m.nice m.good (C.city.healthy Y)
    (read_dew (down_reads _ _ e _ hx hy g) h) m.along s.pay).1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
