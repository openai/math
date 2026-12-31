module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Brim

/-!
# Strict reservoir price over canopy

A classical point through the canopy arrives by boarding. Its reduction
is an actor translate of our marked data. The markings differ by a shift,
so the through string is near (after that shift) the radio at some strictly
positive depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark
open _root_.CategoryTheory Scene Topology
variable {F : FieldOver R.toGround} {C : Scene S F} {t : unitBall F.K}
  {b c : Badge S R.home}

lemma spot_center {X : Space R.k} (x : X F.ring) :
    F.naturalEnv.center x = Axle.spot (X.map F.red x) := by
  have surj : Function.Surjective F.residue :=
    fun z => ⟨_,F.residue.commutes z⟩
  have m : primeMap F.red ⊥ = IsLocalRing.closedPoint F.naturalEnv.R :=
    PrimeSpectrum.ext_iff.mpr (IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective F.residue surj))
  rw [Axle.spot,bpt,ptMap_comp,ptMap_ofPoint]
  exact ((point_map F.red x ⊥).trans (congrArg (point x) m)).symm.trans
    (congrArg _ (Subsingleton.elim ..))

lemma shift (e : c.data = b.data) : ∃ j : R.JAll, j • b = c := by
  let u (i) := c.g i * (b.g i)⁻¹
  have hu i : R.ratF R.home (u i) = u i := by
    have g := c.mark i
    rw [Shape.Mark,e] at g
    have h := b.mark i
    rw [Shape.Mark] at h
    unfold u
    rw [map_mul,map_inv]
    exact ((congrArg₂ (fun x y => x * y⁻¹) g h).trans
      (by rw [mul_inv_rev,mul_assoc,mul_inv_cancel_left])).symm
  let j : R.JAll := fun i => ⟨u i,hu i⟩
  refine ⟨j,Badge.ext e.symm (funext fun i => ?_)⟩
  change R.ratMap (fromBase R.home) (u i) * _ = _
  rw [show fromBase R.home = _ from fromBase_baseAlg,Ground.ratMap_id]
  exact inv_mul_cancel_right ..

def Rich (b : Badge S R.home) (l : ℕ) : Prop :=
  ∀ c : Badge S R.home, Axle.spot (c.low l) ∈ b.shade l →
    ∃ (a : S.Actor ⊤ R.home) (ha : a.Fits 0), ha.act b.data = c.data

lemma Rich.price {l} (h : Rich b l) {x : C.Framed}
    (hx : Axle.spot (x.pilot.badge.low l) ∈ b.shade l) (i) :
    0 < (A.reservoirBasin b.coast).stoneHeight x.strings i := by
  obtain ⟨a,ha,eq⟩ := h _ hx
  obtain ⟨j,hj⟩ := shift (c := b.act a ha) eq
  let p := shallow (A.reservoirBasin b.coast) F
  have e : berth (j • x.strings) = berth p.y := by
    change _ = berth (b.coast.radio F)
    rw [berth_radio,berth_smul,berth_strings,← Badge.coast_smul,hj,Badge.coast_act]
  have k : p.Ready := shallow_ready (div_pos A.positive (by norm_num)) (.const one_pos)
  obtain ⟨u,⟨hu,hc⟩,g⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT k.cap)).and (eventually_cross e)).exists
  refine hu.trans_le (k.le_price hc ⟨j⁻¹,?_,?_⟩)
  · change _ ∈ A.D.plaques.extend Set.univ
    rw [full_window]
    trivial
  · rw [inv_inv]
    exact g.mono (fun _ _ => (mul_one _).le)

def Bright (b : Badge S R.home) (l : ℕ) : Prop :=
  ∀ ⦃h : Gauge S l⦄, Brim b h →
    ∀ {A : Ordnance S} {F} {C : Scene S F} {t}, A.Active C t →
    ∀ x : (Layer.plain S l).space F.ring, ∀ hx,
      ((Layer.plain S l).param 0).val x = (t : F.ring) →
      ptMap (Layer.plain S l).base (F.naturalEnv.center x) ∈ b.shade l →
        0 < h F.naturalEnv ⟨x,hx⟩

lemma bright [AxleLaw S] (sp : Springboard S) (r : ∀ᶠ l in atTop, Rich b l) :
    ∀ᶠ l in atTop, Bright b l := by
  obtain ⟨m,board⟩ := AxleLaw.board b
  filter_upwards [eventually_ge_atTop m,r] with l lo hr
  intro h br A F C t act x hx e g
  obtain ⟨v,⟨p⟩⟩ := sp A.D l
  obtain ⟨y,i,hp⟩ := board ⟨_,p⟩ v lo C act.nonzero act.small x e g
  rw [br.pays act p y i x hx hp]
  apply hr.price
  let f := (Layer.plain S l).base
  have d : f.app x = (S.forget le_top).app y.pilot.data := hp.data
  have cen : ptMap f (F.naturalEnv.center x) = Axle.spot (y.pilot.badge.low l) := by
    erw [ValEnv.center,ptMap_point]
    change F.naturalEnv.center (f.app x) = _
    erw [spot_center (f.app x),d, ← (S.forget _).naturality,y.pilot.red]
    rfl
  exact cen ▸ g
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
