module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Notice
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Yoke
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Switchback

/-! Bearing criterion by coupon. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

namespace Tube

variable {a : Tube l H M} {b : Tube l H N} {d : Bool} {g : Gate a b}
variable {p q s : Batch M.N} {p' q' s' : Batch N.N}
variable {k : Road a.stamp s} {k' : Road b.stamp s'}
variable {r : Road p q} {r' : Road p' q'}
variable {v x : Grain M.N} {v' x' : Grain N.N} {R : Region M} {R' : Region N}
variable (w : Notice d k r v R) (w' : Notice d k' r' v' R')

abbrev Through (g : Gate a b) (k : Road a.stamp s) (k' : Road b.stamp s')
    (c : Contract ((a.dial s).rate x) ((b.dial s').rate x')) :=
  ∀ i : a.rate x ≅ b.rate x',
    (∀ᶠ t in l, ∀ h, rep i.hom t =
      a.via.map (kick a.U a.lamps k x.box (a.tick t)) ≫ₐ
      (c.act t h).hom ≫ₐ
      b.via.map (kick b.U b.lamps k'.symm x'.box (b.tick t))) →
    g.Can i

theorem bears_coupon (c : Contract ((a.dial s).rate x) ((b.dial s').rate x'))
    (through : Through g k k' c)
    {j : (a.dial s).pool d q v ≅ (b.dial s').pool d q' v'}
    (g₀ : a.seed x) (e : x.ag = v.ag)
    (g₁ : b.seed x') (e' : x'.ag = v'.ag)
    {f : Shoot M x (load q v)} {u : Shoot N x' x'} {f' : Shoot N x' (load q' v')}
    (fu : f.tape.Uses a.U R) (uu : u.tape.Uses b.U R') (fu' : f'.tape.Uses b.U R')
    (fi : IsIso ((a.dial s).stroke f))
    (sq : Draw c.gross j ((a.dial s).legArrow d f) ((b.dial s').stroke u)
      ((b.dial s').legArrow d f')) :
    g.Bears (crown w.raise w'.raise j) := by
  have m := w.runs g₀ e
  have m' := w'.runs g₁ e'
  exact bears_crown _ _ m.plug m'.plug (through _ (yoke_rep _ _ m.warm m'.warm c))
    (w.permit.ok e fu) (w'.permit.ok rfl uu) (w'.permit.ok e' fu')
    w.ku w'.ku fu uu fu' w.apart w'.apart fi sq

