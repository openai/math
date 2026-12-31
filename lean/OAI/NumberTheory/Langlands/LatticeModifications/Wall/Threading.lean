module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hdr
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Darning.Needle
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.RattleRel

/-!
# Threading a rattle header at high levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space

variable {R : Roster} {S : Shape R} {O P : Layer S} {F : FieldOver R.toGround}

namespace Model

variable {T : Trait S} {M : Model O T} {N : Model P T}

/-- Arrival with specified total raw coordinates. No condition on the label. -/
structure RattleVisit (M : Model O T) (t : unitBall F.K)
    (p : Pilot S F) (z : M.space F.ring) : Prop where
  param : core.proj R.p _ (O.t.app (M.map.app z)) = (t : F.ring)
  data : O.base.app (M.map.app z) = (S.forget le_top).app p.data

variable {t : unitBall F.K} {p : Pilot S F} {z : M.space F.ring}

lemma Arrived.rattleVisit {D : Setting R} {r : Reading D O} {d}
    (h : M.Arrived r t p d z) : M.RattleVisit t p z :=
  ⟨Reading.Arrived.param h,Reading.Arrived.data h⟩

lemma RattleVisit.post (h : M.RattleVisit t p z) (a : M.Map N) (e : a.layer.e = 1) :
    N.RattleVisit t p (a.map.app z) := by
  have hz : N.map.app (a.map.app z) = a.layer.map.app (M.map.app z) :=
    congrArg (fun f => Hom.app f z) a.over
  constructor
  · erw [hz, a.layer.t,e,R.ram_one,h.param]
  · rw [hz, a.layer.base,h.data,S.forget_forget]

end Model

namespace Shape.Rattle

variable {r : S.Rattle} {A : Ordnance S} {n : ℕ}

/-- The total needle sheet carries **all** left arcs across to the
paired right path (with a suitable right framing). -/
def Traverses (r : S.Rattle) (A : Ordnance S)
    {M : Model O A.T} (b : Darning M.farm r.dst n) : Prop :=
  ∀ ⦃F t⦄ ⦃C : Scene S F⦄ ⦃D : Scene r.dst F⦄ (x : C.Framed),
    A.Active C t → r.Agrees C D →
    ∀ z, M.RattleVisit t x.pilot z →
      ∃ y : D.Framed, r.Tied x.strings y.strings ∧ b.Through z y.pilot.data

lemma Traverses.pre {M : Model O A.T} {N : Model P A.T}
    {b : Darning N.farm r.dst n} (hb : r.Traverses A b)
    (a : M.Map N) (e : a.layer.e = 1) :
    r.Traverses A (b.pre a) := by
  intro F t C D x hc ag z hz
  obtain ⟨y,hxy,hy⟩ := hb x hc ag _ (hz.post a e)
  exact ⟨y,hxy,hy.pre a z⟩

lemma Traverses.arrived {X : A.Rig} {b : Darning X.farm r.dst n}
    (hb : r.Traverses A b) {C : Scene S F} {D : Scene r.dst F}
    (x : C.Framed) {t} (hc : A.Active C t) (ag : r.Agrees C D)
    {d z} (hz : X.M.Arrived X.r t x.pilot d z) :
    ∃ y : D.Framed, r.Tied x.strings y.strings ∧ b.Through z y.pilot.data :=
  hb x hc ag z hz.rattleVisit

namespace Hdr

/-- Darnings at all right finite levels `n`, applicable at
any sufficiently high left source level (depending on `n`).
-/
def Threads (h : r.Hdr A) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ m, ∀ {O : Layer S} (Y : A.Cell O) (hy : h.On Y),
    m ≤ O.level → ∃ b : Darning Y.farm r.dst n,
      b.Valid (fun w => h.right Y hy (w ∘ r.perm)) ∧ r.Traverses A b

lemma Threads.cofinal [ScreenAPI R] {h : r.Hdr A} (ht : h.Threads)
    (hv : h.Valid) (a : A.Armed) (b : A.Body)
    (X : A.Rig) {n : ℕ} (hn : 0 < n) :
    ∃ Y ≥ X, ∃ hy : h.On Y.cell, ∃ u : Darning Y.farm r.dst n,
      u.Valid (fun w => h.right Y.cell hy (w ∘ r.perm)) ∧ r.Traverses A u := by
  obtain ⟨m,hm⟩ := ht n hn
  obtain ⟨X',hh,hge⟩ := hv.toValid.rig b m
  obtain ⟨Y,hx,⟨j⟩⟩ := a.upper X X'
  exact ⟨Y,hx, hh.next j.cell, hm Y.cell (hh.next j.cell) (hge.trans (ENat.natCast_le_natCast.mp j.map.layer.le))⟩

end Hdr
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
