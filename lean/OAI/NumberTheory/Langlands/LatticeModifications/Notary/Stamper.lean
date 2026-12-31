module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet

/-!
# Joint arithmetic stamp

Joint selection of wax over a finite campaign. Always a year-local choice.
Funded from pairwise leads.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary

open Terrain Filter Query

variable {B : Backdrop} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

abbrev Notice (S : FieldSetup F) (W : WireSys B.N) :=
  ∀ w, Query (B.Cuts S W w)

def stamp {α : Type} {W : WireSys B.N}
    (q : α → Notice S W) (w : Sigils) : B.Cuts S W w :=
  pick (joint fun a => q a w) w.serial

def twin {W : WireSys B.N}
    (p q : Notice S W) (w : Sigils) : B.Cuts S W w :=
  stamp (fun b : Bool => if b then q else p) w

variable [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {T : I → WireSys B.N}

structure Claim (S : FieldSetup F) (T : I → WireSys B.N) where
  o : Outpost B
  l : S.Scope o.p
  y : ℕ → S.QuakeShape
  j : ℕ
  run : Mission.Run T o l y
  limit : Terrain l y
  fleck : run.Fleck j
  u : ℝ

namespace Claim

variable (p : Claim S T) (U : UFrame I) (z : I → Badge → ℕ) (A : Badges)

abbrev notices (i : I) : Notice S (T i) :=
  (p.run i).wax p.fleck.blot (fun k => p.fleck.center ⟨i,k⟩) p.u

abbrev session := p.run.session p.limit z A p.fleck p.u
abbrev lease := p.run.lease p.limit z A p.fleck

structure Valid : Prop where
  live : p.run.Live U p.limit z A
  redeemable : (p.lease z A).Redeemable (p.run.during U) p.u

abbrev Redeems := p.run.Redeems U z A p.fleck p.u
abbrev Leads (q : Claim S T) := (p.session z A).Leads U (q.session z A)

structure Peer (q : Claim S T) : Prop where
  fst : p.Valid U z A
  snd : q.Valid U z A
  forward : p.Leads U z A q
  backward : q.Leads U z A p

variable {p U z A} {q : Claim S T}

lemma Valid.session (h : p.Valid U z A) : (p.session z A).Live U :=
  h.live.session _ h.redeemable.pos

lemma Valid.redeems (h : p.Valid U z A)
    {x : ∀ i, B.Cuts S (T i) (A.withZoom (z i))} {y} (hx : p.run.Takes U x y) :
    p.Redeems U z A x ↔ (p.lease z A).Redeems (p.run.during U) p.u y :=
  Mission.Run.redeems_iff h.live h.redeemable hx

lemma Leads.self (h : p.Leads U z A q) : p.Leads U z A p := by
  intro η he
  obtain ⟨x,a,b,-⟩ := h η he
  exact ⟨x,a,b,a⟩

lemma Peer.symm (h : p.Peer U z A q) : q.Peer U z A p :=
  ⟨h.snd,h.fst,h.backward,h.forward⟩

end Claim

variable {U : UFrame I} {z : I → Badge → ℕ} {A : Badges}

lemma Claim.Valid.serial {p : Claim S T} (h : p.Valid U z A) (ne : A.Nonempty) :
    Tendsto (fun i => (A.withZoom (z i)).serial) U.f atTop := by
  refine tendsto_atTop.2 fun n => ?_
  have t := h.live.valid.flight.serial ne
  have e : ∀ᶠ i in (p.run.during U).f, n ≤ (A.withZoom (z i.1)).serial :=
    t.eventually (eventually_ge_atTop n)
  filter_upwards [U.eventually_bind.mp e] with i hi
  exact hi.exists.choose_spec

lemma stamp_redeems {α : Type} [Finite α] {p : α → Claim S T}
    (v : ∀ a, (p a).Valid U z A)
    (h : ∀ a b, (p a).Leads U z A (p b))
    (ne : A.Nonempty) (a : α) :
    (p a).Redeems U z A
      (fun i => stamp (fun b => (p b).notices i) (A.withZoom (z i))) := by
  let : Nonempty α := ⟨a⟩
  have d := Seek.Session.funded (fun b => (v b).session)
    (fun b => (v b).redeemable.full) h
  have t := d.possible.pass ((v a).serial ne)
  have e (b i) : ((p b).session z A).request i =
      (p b).notices i (A.withZoom (z i)) :=
    Mission.Run.request_eq ..
  simp_rw [e] at t
  exact t.joint a

lemma Claim.Peer.twin_redeems {p q : Claim S T}
    (h : p.Peer U z A q) (ne : A.Nonempty) :
    let x := fun i => twin (p.notices i) (q.notices i) (A.withZoom (z i))
    p.Redeems U z A x ∧ q.Redeems U z A x := by
  let r (b : Bool) := if b then q else p
  have v : ∀ b, (r b).Valid U z A
    | false => h.fst
    | true => h.snd
  have e : ∀ a b, (r a).Leads U z A (r b)
    | false, false => h.forward.self
    | false, true => h.forward
    | true, false => h.backward
    | true, true => h.backward.self
  have k := stamp_redeems v e ne
  simp only [twin, show ∀ (b : Bool) i, (if b then q.notices i else p.notices i)
      = (r b).notices i from fun b i => by cases b <;> rfl]
  exact ⟨k false,k true⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Notary
