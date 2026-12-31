module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.CoolCube
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.CoolTwine
import OAI.NumberTheory.Langlands.LatticeModifications.Fire.CoolBeat

/-!
# Cooling bare cube tests from actor to actual mixers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Fire Cube Mirror
open scoped Ac
open Dust

namespace Stove
variable {s : Stove} {S : Shelf}
variable [BoardKit] {M : s.Press}
  {n : ℕ} {T : Finset ℕ} {A : Vtx n → Badges} {Y : Fin n → Badges}

def fed (a : Mixer (fun j => s.m.b.v (Y j))) :=
  lace s.F (fun j => s.g.π (Y j)) a

def fedAt (a : Mixer (fun j => s.m.b.v (Y j))) (k) :=
  lace (s.J k) (fun j => (s.h k).π (Y j)) a

omit [BoardKit] in
lemma Burns.fed_under (b : s.Burns S) (seen : s.Seen S M) (h : Hand S T A Y)
    (a : Mixer (fun j => s.m.b.v (Y j)))
    (one : ∀ k, (s.c k).rank (s.J k a.C) = 1) (l) :
    Under s.V (s.triple A)
      (fun _ => presses s.G.counter s.g.book A (fed a) l)
      (fun k => presses (s.c k).counter (s.h k).book A (fedAt a k) l) := by
  refine under_balance (A := A) (X := fun v => (s.line (A v)).wr a.C)
    (g := bolt s.g.book A (fed a)) (y := fun k => bolt (s.h k).book A (fedAt a k))
    (bolt s.m.b A a)
    (fun v => (b.line_of (h.sub v) (seen (h.sub v))).wr one) ?_ l
  intro v w e
  have t := h.step v w _ e.step.choose_spec
  exact ⟨plug_sq (b.quotient.mul_link t (h.sub w))
      (lace_sq s.F (fun j => s.g.π (Y j)) a e.step.choose),
    b.quotient_actual.mono fun k q => plug_sq (q.mul_link t (h.sub w))
      (lace_sq (s.J k) (fun j => (s.h k).π (Y j)) a e.step.choose)⟩

lemma Burns.cool (b : s.Burns S) (r : Rings s.G) (seen : s.Seen S M)
    (h : Hand S T A Y) : s.Cool A Y := by
  rintro m x ⟨y,hx,hy⟩
  have c (j) : Coil S (fun B => m • Badges.width B = (Y j).width) m (Y j) (y j) :=
    b.coil r (hy j) (axis_sub h j)
  unfold Coil at c
  choose z one actor window using c
  let a := Mixer.make z
  refine ⟨fedAt a,b.quotient_actual.mono fun k q => ?_,fun l => ?_⟩
  · choose w splice tw using fun j => window j k q
    exact ⟨w,lace_make _ (fun j => one j k) splice,tw⟩
  · choose w splice beats using actor
    have unit (j) : s.G.rank (s.F (z j).carrier) = 1 := by
      obtain ⟨_,_,e⟩ := splice j
      exact (s.G.isRank.iso e.iso).trans (beats j).rank'
    have run : (fed a).Runs s.G.rank w := lace_make _ unit splice
    have le := presses_beats _ _ A hx run beats l
    have fd := b.fed_under seen h a (fun k => (lace_one _ (fun j => one j k)).one) l
    exact fun ε e => (fd ε e).mono fun _ f => le.trans f

end Stove

lemma cooling [BoardKit] : Cooling := fun h b r m => b.cool r m h

theorem smoking [BoardKit] : Flue := cooling.flue

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
