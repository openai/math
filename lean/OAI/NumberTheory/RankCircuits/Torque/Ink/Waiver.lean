/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Pair
public import OAI.NumberTheory.RankCircuits.Rich.Mask

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Potential

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


namespace HX.Obj.Flag

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

/-- The slope proxy associated to a hot test flag, normalized to a
monotone, submodular, dimension-like potential at `box 2`. -/
def tangent (F : V.Flag) (U : V.Sub) : G.R :=
  (2 * U.dim - F.moment U)/4

@[legal] theorem legal_tangent : Legal (@tangent G _ C) := by unfold tangent; legal

@[simp] theorem tangent_bot (F : V.Flag) : F.tangent ⊥ = 0 := by simp [tangent]

theorem box.tangent {F : V.Flag} (b : F.box 2) {U L} (h : U ≤ L) :
    F.tangent U ≤ F.tangent L ∧ F.tangent L - F.tangent U ≤ L.dim - U.dim := by
  have m := b.moment_slope h
  rw [show G.res 2 = 2 by rtrop] at m
  unfold Flag.tangent; constructor <;> linarith [abs_le.mp m]

theorem box.tangent_leak {F : V.Flag} (b : F.box 2) (U L) :
    F.tangent U - F.tangent L ≤ U.leak L := by
  unfold Sub.leak
  cash [b.tangent (inf_le_left (a := U) (b := L)),
    b.tangent (inf_le_right (a := U) (b := L))]

theorem tangent_submod (F : V.Flag) (U L) :
    F.tangent (U ⊓ L) + F.tangent (U ⊔ L) ≤ F.tangent U + F.tangent L := by
  unfold tangent
  linarith [F.supermodular_moment U L, U.dim_inf_add_sup L]

end HX.Obj.Flag

namespace Square.Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X : C.Obj} {X' : HPrime → H.Obj} (a : W.Bundle X X')
  [W.Sound]

private theorem tangent_refund {p} (hp : p ∈ t.primes) {Y : H.Obj} (q : X' p ⟶ₕ Y)
    {F : Y.Flag} (b : F.box 2) (U V) :
    let m Z := q.image (a.red p Z)
    F.tangent (m (U ⊓ V)) + F.tangent (m (U ⊔ V)) - (F.tangent (m U) + F.tangent (m V))
      ≤ a.refund a (Hom.id X) U V p := by
  intro m
  have mono : Monotone m := fun _ _ h => q.image_mono (a.red_mono hp h)
  have i : m (U ⊓ V) ≤ m U ⊓ m V := le_inf (mono inf_le_left) (mono inf_le_right)

  have r : (m (U ⊔ V)).leak (m U ⊔ m V) ≤ a.refund a (Hom.id X) U V p := by
    have f : (Hom.id X).image U = U := by ext; simp [Hom.mem_image]
    have g : (Hom.id _).image (a.red p U) = a.red p U := by ext; simp [Hom.mem_image]
    unfold m
    rw [←q.image_sup, (a.arrow_id.spec hp).refund_eq]
    simp only [Hom.pass,f,g]
    exact q.leak_image_le _ _
  cash [(b.tangent i).1, b.tangent_leak (m (U ⊔ V)) (m U ⊔ m V), F.tangent_submod (m U) (m V)]

open scoped HX.Sizes

theorem tangent_waiver {Y : HPrime → H.Obj}
    (K : HFinset hPrimes) [G.Light K] (hk : K ⊆ t.pays)
    (q : ∀ p, X' p ⟶ₕ Y p)
    (view : ∀ p, X.Flag → (Y p).Flag)
    (cuts : ∀ p ∈ K, ∀ B r, (view p B).cut r = (q p).image (a.red p (B.cut r)))
    (zero : ∀ p ∈ K, view p 0 = 0)
    (F : ∀ p, (Y p).Flag) (b : ∀ p ∈ K, (F p).box 2)
    (ly : Legal Y := by legal) (lq : Legal q := by legal)
    (lv : Legal view := by legal) (lf : Legal F := by legal) :
    ∃ φ, a.Waives φ ∧ ∀ B, B.lift φ =
      Scale.sumOn K (fun p => (2 * (view p B).tr - (view p B).pair (F p))/4) := by
  have lx : Legal X' := a.legal_hot
  let w (p) (U) := (F p).tangent ((q p).image (a.red p U))
  have lw : Legal w := by unfold w; legal
  let φ (U) := Scale.sumOn K (fun p => w p U)
  have hp {p} (h : p ∈ K) : p ∈ t.primes := t.only (hk h)
  have z : φ ⊥ = 0 := by
    unfold φ w
    focus_sum +ae
    intro p h
    simp [a.red_bot (hp h)]

  have : t.r.Light K := Scale.light_of_subset hk
  have card := t.r.light_mod K
  have lip (U V) : φ U - φ V ≤ G.res (HFinset.card K) * (G.res t.bar * U.leak V) := by
    unfold φ w
    rw [←Scale.sumOn_const K]
    focus_sum +ae
    intro p h
    exact ((b p h).tangent_leak _ _).trans (((q p).leak_image_le _ _).trans (a.red_leak (hp h) U V))
  refine ⟨φ, ⟨by unfold φ; legal, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := W.fertile
    have := W.warm
    unfold φ w Flag.tangent Scale.sumOn
    rich
  · intro U
    rtrop [lip U ⊥, lip ⊥ U, a.mod_dim]
  · intro U V d
    unfold Sub.delta at d
    rtrop [lip U V, lip V U]
  · intro U V
    unfold rebate
    refine le_trans ?_ (Scale.sumOn_le_of_subset (f := a.refund a (Hom.id X) U V)
      (a.legal_refund_p _ _ _ _) hk (fun _ _ _ => refund_nonneg ..))
    unfold φ
    focus_sum +ae
    intro p h
    exact a.tangent_refund (hp h) (q p) (b p h) U V
  · intro B
    trans Scale.sumOn K (fun p => B.lift (w p))
    · exact B.lift_mix (HMeasure.count K) w
    focus_sum +ae
    intro p h
    unfold Flag.pair
    layer r
    unfold w Flag.tangent
    rw [←cuts p h, ←cuts p h, zero p h]
    ring
