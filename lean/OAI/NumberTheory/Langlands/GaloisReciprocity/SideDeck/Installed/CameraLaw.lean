module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pose
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Premium
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Accounting for lens lengths and gains

The pose gives honesty and the concrete realizations requested in
`Exposed`. Left marginal comes from arithmetic Marginal (of Closeup),
integrated over evaluations. Cropping to the lens only decreases gains,
so arithmetic premiums give the specialization gains bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {D : LowDeck k b F}
variable {X Y U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

namespace Installed

variable (r : D.Installed)
include r

theorem exposed : D.Exposed where
  honest := by
    intro d X Y w t h A x y
    obtain ⟨P⟩ := r.pose h A
    rw [Surface.hit, ← P.size]
    exact congrArg rk (P.input x y)
  generates := r.gen
  lens_rank h := by
    obtain ⟨w,g⟩ := (h.eventually_wide (k := k) (s := .low)).exists
    obtain ⟨t,g⟩ := g.exists
    obtain ⟨P⟩ := r.pose g finiteKit.unit
    exact P.rank r.toReady g
  image h A := by
    obtain ⟨P⟩ := r.pose h A
    exact ⟨{
      cut := P.cut
      cut_bot := P.bot
      cut_top := P.top_lens r.toReady h
      cut_inf := P.inf
      cut_sup := P.sup
      rk_cut := P.size
      cut_left x := by
        rw [P.top, P.left, pair, pair, ← inf_assoc,
          inf_eq_left.mpr (r.sp_mono (r.hp h) le_top)]
      cut_right y := by
        rw [P.top, P.right, pair, pair, inf_left_comm,
          inf_eq_left.mpr (r.sp_mono (r.hp h) le_top)]
      zoned_left := P.zone r.toReady h (r.gen _ _ _)
      zoned_right := P.zone_right r.toReady h (r.gen _ _ _)
    }⟩

theorem rank (on : d.On X Y) :
    (F.lens d X Y).screen.rank = 1 ↔ 0 < d.area X Y := by
  by_cases h : d.Aims X Y
  · exact r.exposed.lens_rank h
  · simp [r.dark h, r.law.unlit on h]

theorem rank_zero (on : d.On X Y) (e : d.area X Y = 0) :
    (F.lens d X Y).screen.rank = 0 :=
  (F.lens d X Y).screen.rank_spec.resolve_right (fun h => ((r.rank on).mp h).ne' e)

theorem area_left (on : d.On X Y) (x : (F.slot X).Cut A) :
    d.area X Y * rk ((F.left d X Y).cut x) = d.contact K (F.occ x) Y.thick := by
  by_cases g : d.Aims X Y
  swap
  · have e := r.law.unlit on g
    rw [e, zero_mul]
    exact le_antisymm (d.contact_nonneg ..)
      ((d.contact_mono (r.slot.occ_le x) .rfl).trans_eq e)
  obtain ⟨w,g⟩ := (g.eventually_wide (k := k) (s := .low)).exists
  obtain ⟨t,h⟩ := g.exists
  obtain ⟨P⟩ := r.pose h A
  rw [← P.size, P.left, pair, r.sp_top h.broad_right,
    ← (h.stop r.law).integral_elength, ← r.law.avg_contact on.valid]
  refine integral_congr_ae (Eventually.of_forall fun e => ?_)
  exact (r.marg x (r.hp h) (h.aims.form _) h.broad (by simpa using h.tall e)).trans
    (k.contact_congr _ _ _ (r.deck.occ_read x) .rfl)

theorem mod_left (on : d.On X Y) : (F.left d X Y).Mod := by
  intro A x y
  simp only [Beam.lip_apply]
  by_cases e : d.area X Y = 0
  · simp only [(F.lens d X Y).screen.trivial_cut (r.rank_zero on e)]
  apply mul_left_cancel₀ e
  simp only [mul_add, r.area_left on]
  rw [add_comm, ← Shot.contact_add_left, ← Shot.contact_add_left]
  exact d.contact_congr (r.slot.occ_mod x y) .rfl

theorem hit_into (on : d.On X Y) (m : U.Starts X)
    (x : (F.slot U).Cut A) (y : (F.slot Y).Cut A) :
    F.hit d (F.into m x) y = F.hit d x y := by
  by_cases g : d.Aims X Y
  · obtain ⟨w,g⟩ := (g.eventually_wide (k := k) (s := .low)).exists
    obtain ⟨t,h⟩ := g.exists
    rw [r.exposed.honest h, r.exposed.honest (h.mono m (.refl _)),
      r.sp_into h.broad_left]
  · have e := r.law.unlit on g
    have e' : d.area U Y = 0 :=
      le_antisymm ((d.contact_mono m .rfl).trans_eq e) (d.area_nonneg ..)
    simp [Surface.hit, e, e']

theorem lensLaw : F.LensLaw where
  lens_flip := r.turn
  lens_rank := r.rank
  area_left h _ x := r.area_left h x
  mod_left := r.mod_left
  hit_into h m _ x y := r.hit_into h m x y
  charges_left d X Y h reg := by
    intro A x y
    have gains := eventually_all.mpr (fun i => r.exposed.gain r.law.toValid r.deck (h.on i) x y)
    obtain ⟨w,gw,hw⟩ := (gains.and (eventually_gt_atTop X.thick.mass)).exists
    obtain ⟨t,gt⟩ := (eventually_all.mpr gw).exists
    exact r.bill_pays reg hw (fun i => (d i).p)
      (fun i => r.law.retained (h.on i).valid.1) h.inj t x y _ gt

end Installed
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck
