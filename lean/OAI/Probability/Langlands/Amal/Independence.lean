module

public import OAI.Probability.Langlands.Amal.Stock.Points
import OAI.Probability.Langlands.Amal.Duet
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Pinned projector independence
-/



noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Bridge Ctx

namespace ForkPair

abbrev tri := ((leaf false).pair (.leaf false)).pair (.leaf true)

def leg : Bool → edge.Emb tri
  | false => .pair (.inl ..) (.refl _)
  | true => .pair (.inr ..) (.refl _)

variable {A : Ac.{0}} [Tensor A] {R H D : A}

theorem descend (q : Mor (R ⊗ₒ D) (R ⊗ₒ D))
    (eq : place q (leg false) = place q (leg true))
    {v : Ctx Bool} (e f : edge.Emb v) (h : e (.inr ()) = f (.inr ())) :
    place q e = place q f := by
  by_cases k : e (.inl ()) = f (.inl ())
  · rw [show e = f from Emb.ext (by rintro (_|_); exact k; exact h)]
  let g : tri.pos → v.pos
    | .inl (.inl _) => e (.inl ())
    | .inl (.inr _) => f (.inl ())
    | .inr _ => e (.inr ())
  have inj : Function.Injective g := by
    have x : e (.inl ()) ≠ e (.inr ()) := e.injective.ne (by simp)
    have y : f (.inl ()) ≠ e (.inr ()) := by rw [h]; exact f.injective.ne (by simp)
    rintro ((_|_)|_) ((_|_)|_) <;> simp [g,x,y,k,x.symm,y.symm,Ne.symm k]
  let p : tri.Emb v := ⟨g,inj,by
    rintro ((_|_)|_); exact e.lab _; exact f.lab _; exact e.lab _⟩
  rw [show e = (leg false).trans p from Emb.ext (by rintro (_|_) <;> rfl),
    show f = (leg true).trans p from Emb.ext (by rintro (_|_); rfl; exact h.symm)]
  rw [place_send,place_send,Emb.port_trans,Emb.port_trans,send_trans,send_trans,
    ← place_send,← place_send,eq]

def side (k : Bool) (a : Mor R R) : Mor (R ⊗ₒ R) (R ⊗ₒ R) :=
  cond k (R ◁ₐ a) (a ▷ₐ R)

def two (a : Mor R R) (d : Mor D D) (i : edge.pos) :
    Mor (obj R D (edge.lab i)) (obj R D (edge.lab i)) :=
  match i with
  | .inl _ => a
  | .inr _ => d

def three (a b : Mor R R) (d : Mor D D) (i : tri.pos) :
    Mor (obj R D (tri.lab i)) (obj R D (tri.lab i)) :=
  match i with
  | .inl (.inl _) => a
  | .inl (.inr _) => b
  | .inr _ => d

theorem leg_send (k : Bool) (a : Mor R R) (d : Mor D D) :
    send ((leg k).port (obj R D)) (a ⊗ₐ d) = side k a ⊗ₐ d := by
  cases k
  · refine send_emb (obj R D) (leg false) (two a d) (three a (aid _) d)
      (by rintro (_|_) <;> rfl) ?_
    rintro ((_|_)|_) h
    · exact (h ⟨.inl (),rfl⟩).elim
    · rfl
    · exact (h ⟨.inr (),rfl⟩).elim
  · refine send_emb (obj R D) (leg true) (two a d) (three (aid _) a d)
      (by rintro (_|_) <;> rfl) ?_
    rintro ((_|_)|_) h
    · rfl
    · exact (h ⟨.inl (),rfl⟩).elim
    · exact (h ⟨.inr (),rfl⟩).elim

variable (e : IsoA R (H ⊗ₒ H))

def mixed (D : A) : Port (R ⊗ₒ D) ((R ⊗ₒ R) ⊗ₒ D) :=
  duet ((Port.ofIso e).trans
    (duet ((Port.inl H H).trans (.ofIso e.symm)) ((Port.inr H H).trans (.ofIso e.symm))))
    (.refl D)

theorem mixed_send (k : Bool) (a : Mor R R) (b : Mor H H) (d : Mor D D)
    (h : a ≫ₐ e.hom = e.hom ≫ₐ side k b) :
    send ((leg k).port (obj R D)) (a ⊗ₐ d) = send (mixed e D) (a ⊗ₐ d) := by
  have hi : send (.ofIso e.symm) (side k b) = a := by
    rw [send_ofIso_eq,IsoA.symm_hom,← e.hom_isIso.cancel_left,
      IsoA.hom_inv_seq,← Mor.seq_assoc,← h,Mor.seq_assoc,e.hom_inv,Mor.seq_aid]
  rw [leg_send,mixed,duet_send,send_trans,(send_ofIso_eq ..).mpr h,send_refl]
  cases k
  · dsimp only [side,cond] at hi ⊢
    rw [duet_send,send_aid,send_trans,send_inl,hi]
  · dsimp only [side,cond] at hi ⊢
    rw [duet_send,send_aid,send_trans,send_inr,hi]

end ForkPair

namespace Stock

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
local notation "K" => Cube S A


variable {W : World A} (s : Stock Λ W)
variable {E : Set (Cube (Slots Λ ℕ) A)} (w : Witness E)

open ForkPair

local notation "D" => W.j (s.post w)
local notation "Pmix" => mixed s.split.halves D

theorem b_mixed (k : Bool) (m : Moment) :
    Bridge.place (s.b w (k.toNat,m)) (leg k) = send Pmix (s.b w (k.toNat,m)) := by
  rw [place_send]
  unfold b bolt Witness.wave
  generalize (w.p m).f = x
  induction x using Alg.ind with
  | add _ _ u v => rw [Witness.pulse_add,Env.fold_add,Env.eval_add,send_add,send_add,u,v]
  | atom t a =>
    rw [Witness.pulse_atom,Env.fold_atom,Env.eval_atom,project_apply,row_place]
    refine mixed_send _ _ _ (s.split.half.act
      (Rotor.place (Witness.mine (k.toNat,m)) (t.row 0))) _ ?_
    rw [Witness.slot,Rotor.place_trans]
    cases k
    · exact s.split.even _
    · exact s.split.odd _

variable {s w}

theorem Points.mixed_eq (z : s.Points w) (k : Bool) :
    Bridge.place z.q (leg k) = send Pmix z.q := by
  have h := (z.hb k.toNat).place_map (leg k)
  simp only [s.b_mixed w k] at h
  exact h.unique ((z.hb k.toNat).send_map _)

public theorem Points.independent (z : s.Points w) {v : Ctx Bool}
    (e f : edge.Emb v) (h : e (.inr ()) = f (.inr ())) :
    Bridge.place z.q e = Bridge.place z.q f :=
  descend _ ((z.mixed_eq false).trans (z.mixed_eq true).symm) e f h

end Stock
end OAI.Probability.Langlands.Amal
