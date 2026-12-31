module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Line

/-! # Footwork for leaning twice -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} (e : Edict M D ι)

variable {e}

theorem packet_ext {p q : e.Packet} (hb : p.val.box = q.val.box) (ht : p.val.tag = q.val.tag) :
    p = q := by
  have h : p.val = q.val := Sheet.ext hb ht
  cases p; cases q; cases h; rfl

theorem lean_zero (p : e.Packet) : e.lean p 0 = p :=
  packet_ext rfl (add_zero p.val.tag)

theorem lean_add (p : e.Packet) (x y : D) :
    e.lean p (x + y) = e.lean (e.lean p x) y := by
  refine packet_ext rfl (?_ : p.val.tag + .pure (x+y) = (p.val.tag + .pure x) + .pure y)
  rw [add_assoc]
  congr 1
  exact Entry.ext (zero_add _).symm (zero_add _).symm rfl

namespace Leans
variable (L : e.Leans)

theorem wind_add (x y : D) : L.wind (x+y) = L.wind x ⋙ L.wind y := by
  refine CategoryTheory.Functor.ext (fun p => lean_add p x y) ?_
  intro p q f
  exact ((Line.rep f).wind L (x+y)).uniq
    (Line.cast _ _ HEq.rfl (((Line.rep f).wind L x).wind L y))

theorem wind_zero : L.wind 0 = 𝟭 e.Packet := by
  refine CategoryTheory.Functor.ext lean_zero ?_
  intro p q f
  exact ((Line.rep f).wind L 0).uniq (Line.cast _ _ HEq.rfl (Line.rep f))

theorem fly_zero (h : e.head.eff 0) : IsIso (L.fly h) := by
  have hp (p) : IsIso ((L.fly h).app p) :=
    (Track.fly L h p).iso (by
      change p = e.lean p (-0)
      rw [neg_zero, lean_zero])
  exact NatIso.isIso_of_isIso_app _

theorem track_app {F G : e.Packet ⥤ e.Packet} (h : F = G) (p) :
    Track ((eqToIso h).hom.app p) := by
  change Track ((eqToHom h).app _)
  rw [eqToHom_app]
  exact .cast _

variable {a b : D}

theorem fly_add (ha : e.head.eff a) (hb : e.head.eff b)
    (hc : e.head.eff (a+b)) :
    ∃ i : L.wind (-(a+b)) ≅ L.wind (-b) ⋙ L.wind (-a), ∀ p,
      (L.fly hc).app p ≫ i.hom.app p =
        (L.fly ha).app p ≫ (L.wind (-a)).map ((L.fly hb).app p) :=
  ⟨eqToIso (by rw [neg_add_rev,L.wind_add]), fun p =>
    ((Track.fly L hc p).comp (track_app _ p)).uniq
      ((Track.fly L ha p).comp ((Track.fly L hb p).wind L (-a)))⟩

theorem fly_comm (ha : e.head.eff a) (t : D) :
    ∃ i : (L.wind t ⋙ L.wind (-a)) ≅ L.wind (-a) ⋙ L.wind t, ∀ p,
      (L.fly ha).app ((L.wind t).obj p) ≫ i.hom.app p =
        (L.wind t).map ((L.fly ha).app p) :=
  let h : (L.wind t ⋙ L.wind (-a)) = L.wind (-a) ⋙ L.wind t := by
    rw [← L.wind_add, ← L.wind_add, add_comm]
  ⟨eqToIso h, fun p =>
    ((Track.fly L ha ((L.wind t).obj p)).comp (track_app h p)).uniq ((Track.fly L ha p).wind L t)⟩

theorem fly_self (ha : e.head.eff a) (p) :
    (L.fly ha).app ((L.wind (-a)).obj p) = (L.wind (-a)).map ((L.fly ha).app p) :=
  (Track.fly L ha _).uniq ((Track.fly L ha p).wind L (-a))

end Leans

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
