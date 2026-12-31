module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Ride.Kite
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Assay.Token
import OAI.NumberTheory.Langlands.AFBasic

/-! # Bridle: kite secures horizontal fare to meal -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab _root_.Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory Cuisine Flight Hold
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}


namespace Rig.Ride

variable {r : Rig t U F a m b s c z d}
  {E : Ac.{0}} [Abel E] [Measured E]
  (o : r.Ride E)

namespace Kite

variable {o} (k : Kite o)


omit [Serre.Available] [Abel E] [Measured E] in
private lemma fold {G : Ac.{0}} (z : AF G E) {X X' : E} {A A' B B' : G}
    (e : IsoA X (z A)) (e' : IsoA X' (z A'))
    (g : IsoA B A) (g' : IsoA B' A') {s : Mor X X'} {f : Mor B B'} {j : Mor A A'}
    (c : s ≫ₐ e'.hom = e.hom ≫ₐ z.map j)
    (d : f ≫ₐ g'.hom = g.hom ≫ₐ j) :
    s ≫ₐ (e'.trans (z.iso g'.symm)).hom =
      (e.trans (z.iso g.symm)).hom ≫ₐ z.map f := by
  change s ≫ₐ e'.hom ≫ₐ z.map g'.inv = (e.hom ≫ₐ z.map g.inv) ≫ₐ _
  have eq : j ≫ₐ g'.inv = g.inv ≫ₐ f := by
    rw [← g.inv_hom_seq j,← d]; simp
  rw [← Mor.seq_assoc, c, Mor.seq_assoc, Mor.seq_assoc, ← z.map_seq, eq, z.map_seq]

omit [Serre.Available] [Measured E] in
private lemma cross {G : Ac.{0}} [Abel G] (z : AF G E) {X : E} {A B : G}
    (e : IsoA X (z A)) (g : IsoA B A) (S : Sb X) (T : Sb B) (P : Sb A)
    (c : e.hom.push S = z.sub P) (d : g.hom.push T = P) :
    (e.trans (z.iso g.symm)).hom.push S = z.sub T := by
  change (e.hom ≫ₐ z.map g.inv).push _ = _
  rw [Mor.seq_push,c,← z.sub_push_of_monic g.inv_monic, ← d, ← Mor.seq_push]
  simp

variable [CastLaw] [Service]
variable {v v' : k.rider.V}
  (h : k.rider.Here v) (h' : k.rider.Here v')
  (f : k.rider.hedge.Arrow v v')

lemma two : Bino (k.seed h) 0 k.packet :=
  k.hatch.sees (sunny_zero r.pos (k.sunny h))

include h in
lemma ok : Ok U m (k.rider.base v) := r.v.ok (k.two h).free


variable [PackLaw]

abbrev mark := Assay.plate (k.ok h)

def bridle : IsoA (o.box (k.seed h)) (o.purse (k.rider.val v)) :=
  (o.openBox (k.two h) k.lens).trans (o.purse.iso (k.mark h).symm)

lemma bridle_map :
    o.send (k.arrow h h' f) ≫ₐ (k.bridle h').hom =
      (k.bridle h).hom ≫ₐ o.purse.map (k.rider.map f.shoot) :=
  fold _ (o.openBox (k.two h) k.lens) (o.openBox (k.two h') k.lens)
    (k.mark h) (k.mark h') (o.opening _ _ _ _)
    (Assay.plate_rail (k.ok h) (k.ok h') (k.rider.step f.shoot k.rider.y.box))

lemma bridle_fee {y} (hy : 0 ≤ y) (live : Live F a (r.total (k.seed h) o.q) y)
    (g : Assay t U F a m y)
    (sw : Swarm (m.station U F) (k.rider.width v) (k.rider.base v)) :
    (k.bridle h).hom.push (o.range (k.seed h) hy) =
      o.purse.sub (g.token (k.rider.base v)) := by
  have eye := k.hatch.sees live
  exact cross o.purse (o.openBox eye k.lens) (k.mark h) _ _ _
    (o.fee_open eye k.lens hy (g.forms sw)) (g.token_eq (k.ok h))

end Kite
end Rig.Ride
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
