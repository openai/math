module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Weld

/-!
# Lift: pulse choice and objective

Translate the remaining lift question into `ScaleGoal`: battery cuts
as adversaries, show a summed toll lower bound against each such
adversary.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

variable {Z M : Type} [GeneralizedBooleanAlgebra M] {g : Country Z M} {l : LiftSeed Z M d}
variable [Rich l.V] [Rich l.Y] [Rich l.Ym]
set_option linter.unusedSectionVars false

def Cirquee (g : Country Z M) (l : LiftSeed Z M d)
    [Rich l.V] [Rich l.Y] [Rich l.Ym] (P : M → (l.V*l.Y).Cut) : Prop :=
  ∀ c, Pilot l (l.pilot c) (g.mark c l.a l.T) (P c)

theorem cirquee {K} (hl : l.Valid g K) : ∃ P, Cirquee g l P :=
  Classical.skolem.mp fun c =>
    pilot hl (hl.admissible c) (fair_mark g c hl.a_pos.le hl.T_pos.le) (hl.backs c)

namespace Play
variable (e : Play g l)
variable (F : Cord d) [Rich F]

/-- Adversary output in cell `c`. -/
def lamp (P : M → (l.V*l.Y).Cut) (G : (e.X*F).Cut) (c : M) :=
  (e.J F).burn l.Y G (P c)

def endcap (c : M) := curtain F (buy e.r (g.mark c l.J l.T))

def light (P : M → (l.V*l.Y).Cut) (G : (e.X*F).Cut) (c : M) :=
  toll (e.lamp F P G c) (e.endcap F c)

/-- Remaining objective, formulated at nominal mass without padding.
The adversary's expense enters at the same nominal mass. -/
def ScaleGoal (P : M → (l.V*l.Y).Cut) (Ω : M) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ π : Finpartition Ω in atBot,
      ∀ F : Cord d, ∀ [Rich F], Tariff.Battery F → ∀ G,
        d.bill (g.mass Ω l.a * (l.W * g.gross e.x) - ε) ≤
          g.mass Ω l.a • (e.X*F).loss ⊤ G + ∑ c ∈ π.parts, e.light F P G c

end Play

variable {P : M → (l.V*l.Y).Cut} {Ω : M} {S : ℝ}

/-- Sharp pulse for this partition. -/
def Posted (P : M → (l.V*l.Y).Cut) (S : ℝ) (π : Finpartition Ω)
    (q : LiftPulse l) : Prop :=
  Sharp (l.V*l.Y) l.Y (fun c : π.parts => P c.1) S (fun c => q.val c.1)

theorem posting [SemiRotorKit.{0,0}] (P : M → (l.V*l.Y).Cut)
    (hS : 0 < S) (π : Finpartition Ω) : ∃ q, Posted P S π q := by
  classical
  obtain ⟨D,E,q,h⟩ := sharp _ l.Y (clear l.Y) (up l.Y)
    (fun c : π.parts => P c.1) hS
  let f (c : M) := if h : c ∈ π.parts then q ⟨c,h⟩ else (fun _ => 0)
  have v : (fun c : π.parts => f c.val) = q := funext fun c => dite_eq_left c.property
  refine ⟨⟨D,E,f⟩,?_⟩
  simpa only [Posted,v] using h

theorem Posted.power {π : Finpartition Ω} {q} (h : Posted P S π q) :
    Powered l.Y S q.D q.E := h.toPowered

namespace Posted
variable {π : Finpartition Ω} {q : LiftPulse l}

theorem lands (h : Posted P S π q) (hP : Cirquee g l P) (hS : 0 < S) (e : Play g l)
    (c) (hc : c ∈ π.parts) : q.Lands g e.r e.m.val c := by
  have := rich_bat (clear l.Y) h.power.battery
  have := powered_rich h.power hS
  let L := reach _ _ (q.plug e.m.val c) hS (ratio h.power (up l.Y) hS e.compatible)
  change L.push ⊤ ≤ wall q.E (buy e.r (g.mark c l.a l.T))
  rw [←wall_top q.D,←bought e.ready.root.toGood]
  apply le_trans _ (wall_le _ (e.transmit (hP c) fair_zero (e.ready.detects c)))
  exact post_mono _ (fun i =>
    Annual.plug_le (d.g i) (e.p.pay 0 i) (e.m.wire l.Y i) (q.val c i) ⊤ _ (h.fits ⟨c,hc⟩ i))

theorem lower (h : Posted P S π q) (e : Play g l) :
    ∃ (F : Cord d) (_ : Rich F), Tariff.Battery F ∧ ∃ G,
      (e.X*F).loss ⊤ G + S⁻¹ • ∑ c ∈ π.parts, e.light F P G c ≤
      (e.X*q.D).loss ⊤ (q.bad g e.r e.m.val π) := by
  obtain ⟨F,hf,G,_,b⟩ := h.hall e.X _ (up _) e.compatible
    (e.m.wire l.Y) ⊤ (fun c => e.r.mask g c.val l.J l.T)
  have := rich_bat (clear l.Y) hf
  refine ⟨F,inferInstance,hf,G,?_⟩
  have top (D) : e.X.frame D ⊤ = ⊤ := funext fun i => (d.g i).rect_top_top
  simp only [top, ←e.m.convey] at b
  rw [←π.parts.sum_attach,LiftPulse.bad,←π.parts.inf_attach]
  exact b

end Posted

theorem ScaleGoal_shines {q : Finpartition Ω → LiftPulse l}
    (post : ∀ π, Posted P S π (q π)) (e : Play g l)
    (h : e.ScaleGoal P Ω) (hS : 0 < S) (room : g.mass Ω l.a ≤ S)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ π in atBot, d.bill (g.mass Ω l.a / S * l.W * g.gross e.x - ε) ≤
      (e.X*(q π).D).loss ⊤ ((q π).bad g e.r e.m.val π) := by
  filter_upwards [h _ (mul_pos hS he)] with π hπ
  obtain ⟨F,r,hf,G,b⟩ := (post π).lower e
  have t := smul_le_smul_of_nonneg_left
    ((hπ F hf G).trans (add_le_add (smul_le_smul_of_nonneg_right room (nonneg _ ..)) le_rfl))
    (inv_pos.mpr hS).le
  rw [smul_add,inv_smul_smul₀ hS.ne',Bud.smul_bill] at t
  apply le_trans _ (t.trans b)
  apply le_of_eq
  congr 1
  field_simp

variable [SemiRotorKit.{0,0}]

theorem objective {K} (hd : d.Open) (hg : g.Sunny K) (hl : l.Valid g K)
    (Ω : M) (S : ℝ) (hS : 0 < S) (room : g.mass Ω l.a ≤ S)
    (scale : ∀ P, Cirquee g l P → ∀ e : Play g l, e.ScaleGoal P Ω) :
    ∃ q, Lifts g l Ω S q := by
  obtain ⟨P,hP⟩ := cirquee hl
  choose q hq using posting P hS (Ω := Ω)
  refine ⟨q, fun π => (hq π).power, ?_, ?_⟩
  all_goals
    intro X R x p t r m ready
    have := rich_of X hd ready.root.weighs
    have := rich_of R hd ready.weighs
    let e : Play g l := ⟨K,hg,hl,x,X,R,p,t,r,⟨m⟩,ready⟩
  · intro π
    exact (hq π).lands hP hS e
  · exact ScaleGoal_shines hq e (scale P hP e) hS room

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
