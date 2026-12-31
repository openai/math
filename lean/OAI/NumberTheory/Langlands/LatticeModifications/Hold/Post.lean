module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Ector

/-!
# A target calibrated from a reserve station
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]
variable (c : Rider x U m Y)

/-- Data on a calibrated target. -/
structure Post where
  Z : Face
  width : Qty
  mass : ℝ
  a : Batch c.M.N
  seat : c.V
  route : Mor (c.val seat) (meal U c.p a)

variable {c}

namespace Post
variable (P : Post c)

abbrev st := m.station U P.Z
abbrev val : c.G := meal U c.p P.a
abbrev cut (s : Slab U c.p) : Sb P.val := s.k P.width P.a

/-- Relation criteria. Also bundles swell eligibility. -/
structure Pays : Prop where
  here : c.Here P.seat
  route : P.route.IsIso
  swell : ∃ y, Swell c.M P.st P.width P.a y (m.mark P.Z) P.mass
  relates {s : Slab U c.p} (good : s.GoodAt P.st P.width)
      {ι : Type} {C D : TriCat.{0}} {E L : Ac.{0}}
      [Abel E] [Measured E] [Abel L] [Measured L]
      {r : Sun C D ι E L} {z : AF c.G L}
      {n l : ℝ} (e : r.e.Scales n) (pos : 0 < n) (scale : z.Scales l)
      (path : r.s.Path r.F)
      {A : C} {T : D} {q : r.F.obj A ⟶ T}
      (src : r.s.Lit 0 (r.F.obj A)) (tgt : r.s.Lit 0 T)
      {i : Mor (r.read A) (z (c.val P.seat))}
      (ector : Ector c r z i)
      (covers : z.sub (P.cut s) ≤ (i ≫ₐ z.map P.route).push (r.e.sub (r.s.map 0 q).ker))
      {b : ℝ}
      (budget : len E (r.s.val 0 (r.F.obj A)) ≤ b + l / n * (P.mass * s.pay P.width)) :
      r.s.Relates r.F q b

end Post

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
