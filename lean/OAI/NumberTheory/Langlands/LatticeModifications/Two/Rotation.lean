module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Finish

import OAI.NumberTheory.Langlands.AG.QC.Line

import OAI.NumberTheory.Langlands.AG.Finite

/-!
# The rotation morphism

This is a relative q-Frobenius problem in the sense of Turn, using
the relative Grassmannian that chooses U above V. Otherwise, rotation
transports one band directly and one by the q-power rule on lines.
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j : ℕ}
    {X : Space k}

namespace Spin

section Line
variable [Power k q] {a : X ⟶ Plane k n (i+1)} {b : X ⟶ Plane k n i}

lemma ff (q) [Power k q] (h : Below a b) : Below (a ≫ F q) (b ≫ F q) :=
  fun A x => send_mono (power q A) (h x)

private lemma base (h : Below a b) [Fact q.Prime] [ZeroCast k q] :
    (ff q h).line.cls = q • h.line.cls := by
  let g := X.relFrob q
  have e {j} (c : X ⟶ Plane k n j) {A : CommAlgCat.{0} k} (x : X A) :
      (c ≫ F q).app x = c.app (g.app x) :=
    (c.naturality (relFrobAlg q A) x).symm
  let t {j} (c : X ⟶ Plane k n j) : X ⟶ Plane k n j :=
    ⟨fun {A} x => c.app (A := restrictAlg (pfrob k q) A) (g.app x), fun f x =>
      (e c _).symm.trans (((c ≫ F q).naturality f x).trans
        (congrArg ((Plane k n j).map f) (e c _)))⟩
  have w : Below (t a) (t b) := fun _ x => h (g.app x)
  rw [Below.cls_congr (ff q h) w
    (Space.hom_ext (fun _ x => e a x)) (Space.hom_ext (fun _ x => e b x))]
  have : w.line.cls = (h.line.pow q).cls :=
    QC.Line.cls_eq (h.line.frobPowerIso q)
  simpa using this

set_option backward.isDefEq.respectTransparency.types false in
private lemma mult {r} [Power k r] [Power k (q*r)]
    (a : X ⟶ Plane k n i) :
    a ≫ F (q*r) = (a ≫ F q) ≫ F r := by
  apply Space.hom_ext; intro A x
  change send (power (q*r) A) _ = send (power r A) (send (power q A) _)

  rw [← send_comp]
  exact congrArg (fun f => send f (a.app x)) (RingHom.ext (fun z => pow_mul z q r))

lemma power_line (h : Below a b) :
    (ff q h).line.cls = q • h.line.cls := by
  obtain ⟨p,e,hp,_,he,hq⟩ := Power.prop (k := k) (q := q)
  have : Fact p.Prime := ⟨hp⟩
  have : Power k p := ⟨p,1,hp,inferInstance,Nat.zero_lt_one,(pow_one _).symm⟩
  induction e generalizing q with
  | zero => omega
  | succ e ih =>
    by_cases z : e=0
    · subst e
      rw [pow_one] at hq
      subst q
      exact base h
    have : Power k (p^e) := ⟨p,e,hp,inferInstance,by omega,rfl⟩
    rw [pow_succ] at hq
    subst q
    rw [Below.cls_congr (ff _ h) (ff p (ff (p^e) h)) (mult a) (mult b),
        base (ff _ h), ih (by omega) rfl, ← mul_smul, mul_comm]

end Line


variable [Power k q]

private abbrev π := Nest.π (𝟙 (Plane k n (i+1))) whole i

private def wanted : Plus k q n (i+1) ⟶
    (Nest (𝟙 (Plane k n (i+1))) whole i).baseChange (Turn.charMap q) where
  app y := ⟨(F q).app (up.app y),s.app y,y.2.2,le_top⟩
  naturality f y := NestPt.ext ((up ≫ F q).naturality f y) (s.naturality f y)

private def problem :
    Turn.Problem q (π (k := k) (n := n) (i := i))
      (rotate (k := k) (q := q) (n := n) (i := i)) where
  v := up
  g := ⟨fun x => ⟨v.app x,um.app x,x.2.1,le_top⟩,fun _ _ => rfl⟩
  a := wanted
  rad _ := rfl
  v_sol _ := rfl
  a_sol _ := rfl
  surj y := by
    rintro ⟨v',u,l,_⟩ e f
    change v' = up.app y at e
    subst v'
    have eq : (F q).app u = s.app y := congrArg NestPt.plan f
    have w : (up.app y).kernel ≤ ((F q).app u).kernel := by rw [eq]; exact y.2.1
    exact ⟨⟨(u,_),l,w⟩,Subtype.ext (Prod.ext rfl eq),rfl⟩
  inj _ e := Subtype.ext (Prod.ext (congrArg NestPt.plan e) (congrArg NestPt.base e))


end Spin
open Spin

variable [AmpleAPI] [Grass.API]

lemma rotation [Power k q] (hi : i < n) : Rotation k q n i := by
  have := (model_minus (k := k) (q := q) hi).projective.finiteType.representable.scheme
  have := (model_plus (k := k) (q := q) (Nat.succ_pos i) hi).projective.finiteType.representable.scheme
  have t := (Tower.id (projective_plane (k := k) n (i+1))).nest (.top (𝟙 _)) (Nat.zero_le i)
  rw [Nat.add_sub_cancel_left, mul_one,Nat.sub_zero,zero_add] at t
  have sq : Root.LocalSquares (rotate (k := k) (n := n) (i := i) (q := q)) (q^i) := (problem (q := q)).squares t
  exact {
    finite := sq.finite
    rank := sq.rank
    pullA := power_line (q := q) (inU (k := k) (q := q) (n := n) (i := i))
    pullB := rfl
  }

theorem result [HigherAPI] [SerreAPI] [ProperAPI] [GLengthExact k] [PBPushAPI]
    [Power k q] [IsAlgClosed k] :
    Result k q n :=
  finish (fun _ => rotation)

end OAI.NumberTheory.Langlands.LatticeModifications.Two
