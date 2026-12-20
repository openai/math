/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Pool.Volume
public import OAI.NumberTheory.RankCircuits.Crystal.Dispatch
public import OAI.NumberTheory.RankCircuits.Tunnel.Turnstile
public import OAI.NumberTheory.RankCircuits.Rocket.Glass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Arena Tunnel
variable [PlaceAPI] [Rails]
variable {s : Slot} {l : Low s}
variable {z}

private lemma low_carpool {x y} (h : (z.localTube l).Link x y) :
    z.Carpool x y := by
  obtain ⟨X,e,f,_⟩ := (z.localTube_ticket l).mp h
  exact ⟨X,e,f⟩

variable {X Y : z.Z.Pt} {a : topS.R} {b : gS.R}

variable [z.Ukulele]

private lemma replay {A B}
    (hX : z.Exposed l X) (hY : z.Exposed l Y)
    {x y} (hx : (z.localTube l).Link x (z.onto l X))
    (hy : (z.localTube l).Link y (z.onto l Y))
    (hA : Varnish z.E A) (hB : Varnish z.E B) (t : Tracks a b) :
    Tracks ((z.driveActor A X).owe (z.driveActor B Y) a)
      ((z.stageOp s A x).owe (z.stageOp s B y) b) := by
  rw [((z.localTube_varnish l hA).link hx).owe ((z.localTube_varnish l hB).link hy),
    ← ((z.express_varnish l hA).link hX.link).owe ((z.express_varnish l hB).link hY.link),
    ← z.forward_actor hA hX.fits, ← z.forward_actor hB hY.fits]
  exact z.forward.owe (((z.driveActor _).embeds.fits_iff _).mpr hX.fits)
    (((z.driveActor _).embeds.fits_iff _).mpr hY.fits) t

variable (hX : z.Exposed l X) (hY : z.Exposed l Y) {u : Roving z.E}
include hX hY

/-- Sharp coupons to Pool through a scale. -/
theorem overpass (hu : z.Street s u) (t : Tracks a b)
    {g : Scale} (le : g ≤ gS) {c : ℝˢ}
    (paid : ∀ p, z.Stop s p → ∃ A B, Seal p u A B ∧
      ((z.driveActor A X).owe (z.driveActor B Y) a).val ≤ₐ[g.v] c) :
    ((z.poolOp s u (z.onto l X)).owe (z.onto l Y) b).val ≤ₐ[g.v] c := by
  obtain ⟨x,hx⟩ := hX.lower
  obtain ⟨y,hy⟩ := hY.lower
  have h0 : 0 ≤ₐ[g.v] c := by
    obtain ⟨p,hp⟩ := (z.poolCross l).exists_hit
    obtain ⟨A,B,-,e⟩ := paid p hp
    rtrop [Pt.owe_nonneg (z.driveActor A X) (z.driveActor B Y) a]
  by_contra bad
  let d := (z.poolOp s u (z.onto l X)).owe (z.onto l Y) b
  change ¬ d.val ≤ₐ[g.v] c at bad
  let k := gS.res ((c + d.val) / 2)
  have kd : 0 ≤ k ∧ k < d := by unfold k; rtrop
  refine kd.2.not_ge (z.dispatch l (low_carpool hx) (low_carpool hy) hu kd.1 fun p hp => ?_)
  obtain ⟨A,B,h,e⟩ := paid p hp
  refine ⟨A,B,h,?_⟩
  unfold k
  rtrop [replay hX hY hx hy h.1 h.2.1 t]

lemma overpass_eq (hu : z.Street s u)
    (paid : ∀ p, z.Stop s p → ∃ A B, Seal p u A B ∧ z.driveActor A X = z.driveActor B Y) :
    z.poolOp s u (z.onto l X) = z.onto l Y := by
  have o : ((z.poolOp s u (z.onto l X)).owe (z.onto l Y) 0).val ≤ₐ[gS.v] 0 := by
    refine overpass hX hY hu (a:=0) (by rtrop) le_rfl fun p hp => ?_
    obtain ⟨A,B,h,e⟩ := paid p hp
    refine ⟨A,B,h,?_⟩
    rw [e]
    simp; trop
  have zro : (z.poolOp s u (z.onto l X)).owe (z.onto l Y) 0 = 0 :=
    le_antisymm (by rtrop) (Pt.owe_nonneg ..)
  rw [Pt.owe_eq_zero,Pt.shift_zero] at zro
  refine Pt.eq_of_le_of_tr_ge zro ?_
  rw [Obj.Iso.tr]
  obtain ⟨p,hp⟩ := (z.poolCross l).exists_hit
  obtain ⟨A,B,-,e⟩ := paid p hp
  have : X.tr = Y.tr := by rw [← (z.driveActor A).tr X, e, Obj.Iso.tr]
  rtrop [hX.tr,hY.tr]

end OAI.NumberTheory.RankCircuits.Archive
