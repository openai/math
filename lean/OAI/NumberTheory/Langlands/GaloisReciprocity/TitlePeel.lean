module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.CinemaAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Showing
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Footage
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps

/-!
# Peeling at a pitch slot

The peel calculus applies at each evaluation. This is enough:

* Panes peel at this evaluation, by scalar masking in its orbit.
* Titles thus peel by lattice operations with static cuts.
* The evaluated length inequalities integrate cleanly. For this we must
  remove asymptotic width quantification first: base readings commute
  with shuttles and retain their lengths.

Separately we peel a specialized board reduction. Together this controls
meet and join, proving the desired pair of peeling bounds.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Filter _root_.MeasureTheory

variable {R : Arith}

namespace Seat.Rehearsal

variable {K : Sky} {k : Seat R K} {P : k.Peeler} {p : Nat.Primes}
variable (h : k.Rehearsal P p) {C : R.Bundle} {a b : ℝ}
variable {N : k.Mask p}

include h

theorem lrel_pane (law : k.PaneLaw) (e : k.P.Eval p) (F G)
    (hn : k.Orbital p N) :
    P.LRel F e (fun w => k.pane C w p a b (F+G) N) (fun w => k.pane C w p a b G N) := by
  have m := hn.measurable e
  refine (h.calcL e).mono (h.lrel_aper e F (G.restrict m)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (F+G).mass] with w hw
    exact (law.spec C h.hp hn hw a b e m).1.trans (e.ele_of_le
      (h.station_rehearsal.sp_mono _ _ _ _ (h.slot_mono _
        ((F + G).mass_nonneg.trans hw)
        (.of_forall fun z => by by_cases hz : z ∈ N e <;> simp [hz]))))
  · filter_upwards [eventually_ge_atTop G.mass] with w hw
    exact (law.spec C h.hp hn hw a b e m).2

theorem lrel_still (e : k.P.Eval p) (F) (u : C.Cutᵒᵈ) :
    P.LRel F e (fun w => k.still C w p a b u) (fun w => k.still C w p a b u) :=
  (h.calcL e).sp (h.calcG.static F C u.ofDual) a b

theorem lrel_bot (e : k.P.Eval p) (F) (y : k.Footage C p a b) :
    P.LRel F e (fun _ => ⊥) y :=
  (h.calcL e).mono (h.lrel_seed (y := y) e F)
    (.of_forall fun _ => e.ele_of_le bot_le)
    (.of_forall fun _ => e.ele_refl _)

theorem lrel_sup_seed {e : k.P.Eval p} {F} {x y : k.Footage C p a b} (r : P.LRel F e x y) :
    P.LRel F e ((fun w => k.aper C w p a b F) ⊔ x) y := by
  have v := (h.calcL e).sup (h.lrel_seed (y := y) e F) r
  rwa [sup_idem] at v

theorem lrel_finsup {e : k.P.Eval p} {F} {ι : Type} {x y : ι → k.Footage C p a b}
    (r : ∀ i, P.LRel F e (x i) (y i)) (s : Finset ι) :
    P.LRel F e (fun w => s.sup fun i => x i w) (fun w => s.sup fun i => y i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact h.lrel_bot e F _
  | @insert i s _ ih =>
    simp only [Finset.sup_insert]
    exact (h.calcL e).sup (r i) ih

end Seat.Rehearsal

namespace Pitch

variable (g : Geo) {k : Seat R g.K} {M : MountOp g.S R}

structure Backstage (D : LowDeck k M g.F) (P : k.Peeler) (p : Nat.Primes) : Prop
    extends k.Rehearsal P p, k.PaneLaw, k.Silver M p where
  span : g.C.FiniteSpan
  good : g.K.good p
  slotLaw : g.F.SlotLaw
  deck : D.Good
  clings : D.Clings P

namespace Backstage

variable {g} {D : LowDeck k M g.F} {P : k.Peeler} {p : Nat.Primes} (h : Backstage g D P p)
variable {a b w : ℝ} {A : Alphabet}

include h

theorem showing {d F} (watch : Watches g.K p d F) (hw : F.mass < w) :
    Showing g k M p w d F :=
  ⟨⟨h.toLaws,h.toPaneLaw,h.hp,hw.le⟩,h.toSilver,h.span,h.good,watch,hw⟩

theorem lrel_title (e : k.P.Eval p) (F G) (d : Arc) (x : Ray g → g.S.Cut A) :
    P.LRel F e
      (fun w => title g k M w p a b d (F + G) x)
      (fun w => title g k M w p a b d G x) := by
  have := rays_finite h.span p d
  let := Fintype.ofFinite (Rays g p d)
  simp only [title, program_sup]
  let j (τ : Rays g p d) (w : ℝ) :=
    k.still (M.r.tile A) w p a b (OrderDual.toDual (M.trait (x τ)))
  let r (H) (τ : Rays g p d) (w : ℝ) :=
    k.pane (M.r.tile A) w p a b H (curtain g k p d τ)
  refine h.lrel_finsup (x := fun τ => j τ ⊓ r (F + G) τ)
    (y := fun τ => j τ ⊓ r G τ) (fun τ => ?_) Finset.univ
  exact (h.calcL e).inf (h.lrel_still e F _)
    (h.lrel_pane h.toPaneLaw e F G
      (curtain_orbital h.toValid h.good h.span τ))

theorem lrel_clipBoard (e : k.P.Eval p) (F G) (x : g.F.board.Cut A) :
    P.LRel F e
      (fun w => clipBoard g D w p a b (F + G) x)
      (fun w => clipBoard g D w p a b G x) := by
  let X : Shape g.K := ⟨.low,F+G⟩
  let Y : Shape g.K := ⟨.low,G⟩
  let y := (g.F.reduce X).cut x
  have le : Y.Starts X := .of_forall fun z => show G z ≤ F z + G z from
    le_add_of_nonneg_left (F.nonneg z)
  have r : P.Rel F (D.read y) (D.read ((g.F.reduce Y).cut x)) := by
    refine h.calcG.mono (h.calcG.inf (h.calcG.slot F G (M.r.tile A))
      (h.clings F y)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (F+G).mass] with w hw
      exact le_inf ((h.deck.normal y).read.le_slot hw) le_rfl
    · filter_upwards [eventually_gt_atTop (F+G).mass] with w hw
      rw [← h.slotLaw.crop_reduce le, Beam.cut_comp, h.deck.read_crop h.slotLaw le hw]
      exact le_rfl
  exact (h.calcL e).sp r _ _

theorem base_title {d F} (watch : Watches g.K p d F) (hw : F.mass < w)
    (x : Ray g → g.S.Cut A) :
    k.Base (M.r.tile A) p a b F w (fun v => title g k M v p a b d F x) where
  broad := hw.le
  le h' := ((h.showing watch (hw.trans_le h')).zone_title _ _ x).1
  carry r := (h.showing watch (hw.trans_le r.le)).rad_title a b hw r x

theorem base_clipBoard {F : Profile g.K.G} (hw : F.mass < w) (x : g.F.board.Cut A) :
    k.Base (M.r.tile A) p a b F w (fun v => clipBoard g D v p a b F x) :=
  h.base_read (h.deck.normal ((g.F.reduce ⟨.low, F⟩).cut x)).read hw

omit h in
theorem titlePeel (hall : ∀ p, g.K.good p → Backstage g D P p) :
    TitlePeel g D := by
  intro p hp d F G f g' w hw a b A x z V y t
  have h := hall p hp
  have l : F.toFun ≤ᵐ[g.K.κ] (F+G : Profile g.K.G) :=
    .of_forall fun s => le_add_of_nonneg_right (G.nonneg s)
  have gw : G.mass < w := by
    rw [Profile.mass_add] at hw
    exact (le_add_of_nonneg_left F.mass_nonneg).trans_lt hw
  have ap := h.base_aper (C := M.r.tile A) (a := a) (b := b) l hw.le
  have yl := h.base_clipBoard (a := a) (b := b) hw x
  have yr := h.base_clipBoard (a := a) (b := b) gw x
  have tl := h.base_title (a := a) (b := b) (f.add g') hw z
  have tr := h.base_title (a := a) (b := b) g' gw z
  have fw := (Seat.mass_le l).trans hw.le
  exact ⟨h.peel_rk ((ap.sup yl).inf (ap.sup tl)) (yr.inf tr) fw
      (fun e => (h.calcL e).inf
        (h.lrel_sup_seed (h.lrel_clipBoard e F G x))
        (h.lrel_sup_seed (h.lrel_title e F G d z))),
    h.peel_rk (ap.sup (yl.sup tl)) (yr.sup tr) fw
      (fun e => h.lrel_sup_seed ((h.calcL e).sup
        (h.lrel_clipBoard e F G x) (h.lrel_title e F G d z)))⟩

end Backstage
end Pitch
end OAI.NumberTheory.Langlands.GaloisReciprocity
