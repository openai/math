module

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest.Live.OpenChest
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press.Optical
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press.BackInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pommel
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Reins
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Manifest
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Vouched
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Prongs

/-!
# Paid capsule mint through open vaults
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

open Peak Rees LongBridge
variable [Serre.Available.{0}]

namespace Press
variable {e : Staff M} {j : Jubilee P}

abbrev lc (r : Cab M P) (e : Staff M) (j : Jubilee P) : Caller (west r e j) r.lamp :=
  r.caller ..
abbrev rc (r : Cab M P) (e : Staff M) (j : Jubilee P) : Caller (east r e j) r.lamp :=
  r.caller ..

variable (T : Press r e j)

/-- Chest pricing at an open bracket. Even when *both* yaws are
neutral, either wing gives the fees. -/
structure Posts (l : Log r e j) : Prop where
  valid (d) : j.e.P.O.Valid (fee l d)
  left : l.right.yaw = 0 → (T.booth.chest l).vault = screen l false
  right : l.left.yaw = 0 → (T.booth.chest l).vault = screen l true
  live : (T.booth.chest l).Live

/-- Economic inputs at the jubilee. -/
structure Engraved : Prop where
  operating : (j.Q r).Operating
  paved : (j.Q r).Paved
  wind : Clerk.Wind (j.Q r)
  sealed : (j.Q r).Sealed
  reins_x : Ministry.Floor.Reins (v := j.arena r e.z) (j.Q r)
    (j.H.price false j.X) false (lc r e j)
  reins_y : Ministry.Floor.Reins (v := j.arena r e.z) (j.Q r)
    (j.H.price true j.Y) true (rc r e j)
  posts {h} : 0 < h → ∀ l : Log r e j, l.Open T.duo h → T.Posts l
  neutral {h} : 0 < h → ∀ l k : Log r e j,
    l.left.yaw = 0 → l.right.yaw = 0 → k.left.yaw = 0 → k.right.yaw = 0 →
    l.Open T.duo h → k.Open T.duo h → ∀ f,
      T.B.pays l k f ∧
      ∀ t, T.B.beta h t l ≫ₐ (T.B.delta h).map f =
        T.B.base.map f ≫ₐ T.B.beta h t k
  duo : T.duo.Loose
  match_ : T.crest = Sleeve.crest (j.envelope r e.z)
  polish : (j.envelope r e.z).Polish
  valid : T.B.Valid T.duo T.crest (j.envelope r e.z).reader
  px : Arena.Platform (j.envelope r e.z) T.duo.left (lc r e j)
  py : Arena.Platform (j.envelope r e.z) T.duo.right (rc r e j)

namespace Engraved

variable {T} (k : T.Engraved)
include k

private lemma double ⦃h⦄ (pos : 0 < h) (l : Log r e j) (w : l.Open T.duo h) :
    Double (v := j.arena r e.z) T.booth (j.Q r)
      (j.H.price false j.X) (j.H.price true j.Y) l := by
  have p := k.posts pos l w
  let c d := j.e.toll d (fee l d)
  have one : ∃ d, (T.booth.chest l).vault = screen l d ∧ c false + c true = c d := by
    rcases w.single with z | z
    · have e : fee l false = 0 := by unfold fee; dsimp only; rw [z,map_zero]
      have t : c false = 0 := by unfold c; rw [e]; rfl
      exact ⟨true,p.right z,by rw [t,zero_add]⟩
    · have e : fee l true = 0 := by unfold fee; dsimp only; rw [z,map_zero]
      have t : c true = 0 := by unfold c; rw [e]; rfl
      exact ⟨false,p.left z,by rw [t,add_zero]⟩
  obtain ⟨d,v,n⟩ := one
  have e : dialRate T.booth l = (j.Q r).screen (c d) :=
    congrFun v false
  refine ⟨p.valid false,p.valid true,?_,?_,p.live⟩
  · exact e.trans (congrArg _ n.symm)
  · rw [e]
    exact trusted (k.wind.tight _ _ _ (k.sealed.sale d _ (p.valid d)).squeeze) w.swarm

theorem capsule [Payroll.SingleLaw] :
    Capsule T.B T.duo T.crest
      (left r j).teller.schedule (right r j).teller.schedule := by
  have s := capstan k.operating.aboard.full k.double k.paved k.reins_x k.reins_y
  have c : Capsule T.B T.duo T.crest (lc r e j).schedule (rc r e j).schedule := by
    have v := k.valid
    rw [k.match_] at v ⊢
    exact Sleeve.capsule k.duo k.polish k.px k.py v (s.invoice _ rfl rfl)
  exact ⟨fun f => c.left ((left r j).voucher (e.x.wharf (r.station (P.side false))) j.L.hx f),
    fun f => c.right ((right r j).voucher (e.y.wharf (r.station (P.side true))) j.L.hy f)⟩

theorem edition [Payroll.SingleLaw] [Fissure.Dimming] {h w R}
    (hp : P.Good) (pos : 0 < h)
    (o : T.Optical h w R) :
    T.Edition h w R where
  capsule := k.capsule
  shiny _ _ := {
    pad := ⟨2,r.wheel.starts,by decide,rfl⟩
    disjoint := hp.disjoint
    pos := pos
    valid := ⟨_,k.valid⟩
    ready := fun m => (k.posts pos _ m).live.good
    neutral := k.neutral pos _ _
    shines := fun bal => fun slot a => (o bal slot a).1
  }
  dead := fun le n bal => fun slot a => (o bal slot a).2 _ le n
  runs_left v z := by
    have p := k.posts pos _ v.1
    rw [← side_left]
    exact Shows.runs k.operating k.sealed v ⟨p.valid _,p.left z⟩
  runs_right v z := by
    have p := k.posts pos _ v.1
    rw [← side_right]
    exact Shows.runs k.operating k.sealed v ⟨p.valid _,p.right z⟩
