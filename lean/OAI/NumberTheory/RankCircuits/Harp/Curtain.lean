/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Console
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Stack
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Swap

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]

variable {I : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}

theorem peg_plunk [HFinite I] (P : Pool z.E I) (p) :
    z.plunk P (P.pegs p) = z.peep (P.root (ifst p)) (basicPick z.E (isnd p)) (P.rate (ifst p)) := by
  simp only [plunk, pegs_apply, peg_rod, peg_test, peg_rate]

theorem exposes_expanded [topS.Small I] (r : P.Ready g) :
    Loss.Exposed g z.sounds (z.poolLoad P.expanded) (z.poolLoad P) := by
  have := r.small
  have := r.small.finite
  have := rung_small z.E r.scope
  classical
  let F (p : pins I) :=
    z.chirp (P.root (ifst p)) (basicPick z.E (isnd p)) (P.rate (ifst p))
  have lf : Legal F := by unfold F; legal
  have mf (p i) : Loss.Mute z.sounds (F p i) := z.mute_chirp _ (priced_basic _ _) _ _
  let pack (p : pins (Arpeggio z.E I)) : pins I :=
    ipair (ifst (ifst p)) (isnd p)
  let pick (p : pins (Arpeggio z.E I)) : Rung z.E :=
    if EmitAt z.E (P.rate (ifst (ifst p))) 0 (hval (isnd (ifst p)))
    then isnd (ifst p) else rungZero z.E
  have l : Legal pack := by unfold pack; legal
  have l' : Legal pick := by unfold pick; legal
  have old : z.poolLoad P = Loss.rsum (fun p => Loss.rsum (F p)) := by
    simp_rw [poolLoad,z.peg_plunk]
    rfl
  have new : z.poolLoad P.expanded = Loss.rsum (fun p => F (pack p) (pick p)) := by
    unfold poolLoad; congr 1; funext p
    rw [peg_plunk,expanded_root,expanded_rate,z.peep_literal _ _ (r.fine _).literal_total]
    simp only [F,pack,pick,ifst_ipair,isnd_ipair,ratio]
    split <;> simp [chirp, *,up]
  rw [old,new]
  exact (Loss.picked (fun p => mf (pack p)) pick).trans
    ((Loss.picked (fun _ p => Loss.Mute.rsum (mf p)) pack).trans
      (Loss.repeat_exposed (Loss.Mute.rsum fun p => Loss.Mute.rsum (mf p))))

variable {z}

/-- Transfer disclosure to a new loss if the two agree
through g at optimizers of losses exposing the current objective and
the new loss is already stable under rises from the current optimizer. -/
theorem Disclosed.like (s : z.Venue g Z) {w M N}
    (d : z.Disclosed g Z L w M) (n : Loss.Mute z.sounds N)
    (agree : ∀ T, Loss.Exposed g z.sounds L T →
      N (T.prox w Z) =ₐ[g.v] M (T.prox w Z))
    (stable : ∀ Y, Loss.Rise g z.sounds (L.prox w Z) Y →
      N Y =ₐ[g.v] N (L.prox w Z)) :
    z.Disclosed g Z L w N := by
  obtain ⟨r,T,l,m,t⟩ := d
  obtain ⟨U,e,q,p,h⟩ := s.studio.swap (w:=w) m n
    (by rtrop only [agree T l,(m.responsive s.studio w).mod])
    (fun V v _ => (agree V (l.trans v)).symm)
  have a := (m.responsive s.studio w).eq r t
  have b := agree L l.small.refl.exposed
  refine ⟨(q.responsive s.studio w).transfer (p.trans t) ?_, U,l.trans e,q,p.trans t⟩
  exact fun Y rise => (stable Y rise).trans (b.trans (a.symm.trans h.symm))

end OAI.NumberTheory.RankCircuits.Archive
