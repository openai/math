/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Fund

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

namespace Fund

variable {m : Scale} {p : HPrime} {w : ℝˢ} {Z : k.space.Flag}
variable (f : k.Fund m p w Z) {a b : ℝˢ}

local notation "pane" a:arg b:arg => Aperture.mk p a b w 1

/-- A backlighting slot and portrait. -/
structure Bounce (f : k.Fund m p w Z) (a b : ℝˢ) (s : Slot) (V : (z.X s).Flag) : Prop where
  solid : (pane a b).Solid z m
  good : s.Good k.f
  backlit : (pane a b).Backlit z m s
  fits : V.Fits m
  portrait : k.Portrait s Z V
  receives : k.Receives s Z V

theorem bounce (s : Shell p a b) (mass : ¬m.Tiny (fraction p a b)) (narrow : b ≤ 2*a) :
    ∃ u V, Bounce f a b u V := by
  have g := f.range
  have solid : (pane a b).Solid z m :=
    ⟨f.screen.ok s,f.small,f.width.2.1,show ¬m.Tiny w by trop only [f.width],
     m.mod_one,show ¬m.Tiny 1 by trop only, mass⟩
  obtain ⟨u,good,t⟩ := solid.ok.backlight (show m < k.f by trop only [g])
    (by trop only) (by trop only [solid]) (by trop only [solid]) (by trop only [solid])
    (by trop only [solid]) mass narrow
  obtain ⟨V,c,r,v⟩ := f.can good
  exact ⟨u,V,solid,good,t,v,c,r⟩


variable [Soundness]

namespace Bounce

variable {f} {s : Slot} {V : (z.X s).Flag} (c : f.Bounce a b s V)
include c

theorem balance :
    ((pane a b).φ z s V).over (f.image a b) =ₐ[z.G.res m.v]
      f.grant a b * z.G.res w := by
  have l := f.leads c.backlit.fits c.fits c.receives
  rw [Flag.over_eq, sup_comm] at l
  rw [grant,div_mul_cancel₀ _ f.pos.ne',Flag.over_eq]
  have r := c.backlit.tr_rate (c.backlit.slot c.solid) c.fits
  have e := (c.portrait.dist c.good).ntr
  have d := c.solid.spacious c.backlit.2.1
  xrtrop only [l,r,e,d,f.range]

theorem nonneg : 0 ≤ₐ[z.G.res m.v] f.grant a b := by
  xrtrop only [c.balance,Flag.over_nonneg ((pane a b).φ z s V) (f.image a b),f.width,f.range]


theorem owes {h} (u : (pane a b).CanTrim z w h)
    {s' V'} (t : (Aperture.mk p a b w h).Fits z s') (v : V'.Fits m) (l : k.Receives s' Z V') :
    ((Aperture.mk p a b w h).φ z s V).over ((Aperture.mk p a b w h).φ z s' V')
      ≤ₐ[z.G.res m.v] f.grant a b * z.G.res w := by
  let A := (Aperture.mk p a b w h).φ z s V
  let B := (Aperture.mk p a b w h).φ z s' V'
  let C : ((Aperture.mk p a b w h).chamber z).Flag := u.trim_surj.push (f.image a b)
  have i : C.over B =ₐ[z.G.res m.v] 0 := f.lights u t v l
  have j : A.over C ≤ ((pane a b).φ z s V).over (f.image a b) := by
    rw [show A = _ from (u.trim_φ c.backlit.fits V).symm]
    unfold C
    layer x
    rw [u.trim_surj.cut_push,u.trim_surj.cut_push]
    exact Hom.leak_image_le ..
  change A.over B ≤ₐ[_] _
  trop only [i,j,c.balance,A.over_triangle C B]

end Bounce

theorem nonneg (s : Shell p a b) : 0 ≤ₐ[z.G.res m.v] f.grant a b := by
  have i := Shell.sweep (f := fun a b => - f.grant a b) (by trop only [f.range])
    f.small
    (fun h ax xb => by trop only [f.grows h ax xb])
    (fun {x y} h n => by
      by_cases t : m.Tiny (fraction p x y)
      · trop only [f.tiny h t]
      · obtain ⟨_,_,c⟩ := f.bounce h t n
        trop only [c.nonneg]) s
  trop only [i]


theorem pay {J : Type*} (t : Finset J) (s : J → Slot)
    (apart : Pairwise fun i j => (s i).Apart (s j))
    (h : Shell p a b) (span : ∀ i ∈ t, a ≤ (s i).a ∧ (s i).b ≤ b) :
    ∑ i ∈ t, f.grant (s i).a (s i).b ≤ₐ[z.G.res m.v] f.grant a b := by
  classical
  induction t using Finset.strongInductionOn generalizing a with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with e|n
    · rw [e,Finset.sum_empty]; exact f.nonneg h
    obtain ⟨i,it,small⟩ := t.exists_min_image (fun i => (s i).a) n
    obtain ⟨lo,hi⟩ := span i it
    have le := (s i).lt.le
    have l := f.grows (h.left (lo.trans le) hi) lo le
    have r := f.grows h (lo.trans le) hi
    have p := f.nonneg (h.left lo (le.trans hi))
    have e := ih (t.erase i) (Finset.erase_ssubset it)
      (h.right (lo.trans le) hi) (by
        intro j jt
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp jt
        refine ⟨?_, (span j mem).2⟩
        rcases apart ne.symm with l|l
        · exact l
        · exact False.elim ((not_lt.mpr (small j mem)) ((s j).lt.trans_le l)))
    rw [← Finset.add_sum_erase t _ it]
    trop only [l,r,p,e]

end Fund
end OAI.NumberTheory.RankCircuits.SQ.Setup
