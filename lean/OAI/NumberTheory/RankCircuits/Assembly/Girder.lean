/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Coarse
public import OAI.NumberTheory.RankCircuits.Pas.Motion.Cruise

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square Igneous Freeze VF Pas

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

variable {δ θ : ℝˢ} {k : Steps z} {s : Slot}
open ScaleSeq

namespace Igneous.Freeze.Torch

variable (T : Torch z)

omit [PlaceAPI]

def girder (s : Slot) (δ : ℝˢ) : Dial z.Spect (z.main.X s) :=
  ⟨fun k => T.cold s (uniform (T.coarse δ k)), by legal⟩

@[legal] theorem legal_girder : Legal T.girder := by unfold girder; legal

lemma safe_girder (h : Kindling δ) (hk : LoadsRaw k) :
    Safe (uniform (T.coarse δ k)) :=
  T.coarse_safe h fun i => by trop only [hk i]

variable (hs : z.main.Live s) (h : Kindling δ)
include hs h

lemma girder_hom (hk : LoadsRaw k) :
    (T.girder s δ k).hom = z.main.ver s (T.vertical (T.coarse δ k)) :=
  T.cold_uniform_hom hs (T.safe_girder h hk)

lemma tuned_girder :
    (z.helm s).Tuned (T.girder s δ) :=
  ⟨(T.rigged hs).fuel,
    fun _ _ a b => (T.rigged hs).commute (T.safe_girder h a) (T.safe_girder h b),
    fun p a b f => (T.rigged hs).fits p (T.safe_girder h a) (T.safe_girder h b)
      (fun i j hij σ => by
        rw [uniform_apply, uniform_apply, coarse_apply, coarse_apply, f i j hij])⟩

lemma girder_gun :
    (T.girder s δ).Amity (T.gun s) :=
  fun _ _ a b => (T.rigged hs).commute (T.safe_girder h a) (b.safe_rock T)

lemma girder_mast :
    (T.girder s δ).Amity (T.mast s) :=
  fun _ _ a b => (T.rigged hs).commute (T.safe_girder h a) (b.safe_flag T)

lemma girder_yaw (hk : LoadsRaw k) (l) :
    Commute (T.girder s δ k) (T.yaw s l) :=
  (T.rigged hs).commute (T.safe_girder h hk) (T.pivot_safe _)

omit hs in
lemma girder_freight (hs : s.Mod gS) (ht : θ ≼ₐ[pasFuel] 1)
    (hk : ∀ i, |phase s.a (k i)| ≤ θ) :
    z.main.Freight s (T.girder s δ k).hom
      (std (coarseK z.E) * θ^2 / δ * s.mu) := by
  -- cf. coarse_freight
  apply ((T.coarse_signal h hk).freight_uniform T (by trop) (by trop)).relax
  apply AlmostLE.of_le
  rw [mul_assoc, mul_comm s.a]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by trop)).mp s.nu_bounds.2)
    (by trop [coarseK_standard z.E])

end Igneous.Freeze.Torch

omit [PlaceAPI] in
lemma Pas.Ramp.nd₁_le {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
    {S : NSA.Obj.{0}} [HIdx S] [Testable S] [Nonempty S]
    {b : Board S V} {X Y : V.Flag} {u v : S → V.Flag} {m : G.R}
    (hu : Ramp b X u) (hv : Ramp b Y v) (h : ∀ i, (u i).nd₁ (v i) ≤ m) :
    X.nd₁ Y ≤ₐ[G.res (Q 1000000)] m := by
  refine (hu.parcel.d₁ hv.parcel).le.trans (AlmostLE.of_le ?_)
  rw [← rexpect_const (HDist.unif S) m]
  unfold rexpect
  apply reval_mono
  · have h' (f g : S → V.unitView.Pt) (lf : Legal f) (lg : Legal g) :
        Legal (fun i => (f i).d₁ (g i)) := by legal
    exact h' _ _ hu.reg hv.reg
  · legal
  exact h

namespace Assembly.Cab

lemma girder_nd₁ (F : Cab z) (hs : s.Good gS) (h : Kindling δ)
    {p : HParam} (hp : NS p) (hk : LoadsRaw k) :
    (F.torch.mast s k • F.lamp s p).nd₁ (F.torch.girder s δ k • F.lamp s p)
      ≤ₐ[z.main.G.res (Q 1000000)]
        z.main.G.res (std (coarseK z.E) * (p.dome z.E).swap.charge * δ) := by
  have live : z.main.Live s := by trop
  have y := (F.lamp_linen (s:=s) (by trop) hp).ramp
  apply (y.smul ((F.torch.trio live).mast.route hk)).nd₁_le
    (y.smul ((F.torch.tuned_girder live h).route hk))
  intro i
  rw [Flag.nd₁_eq]
  exact (F.beacon hs).d₁_coarse live h (p.ns_dome _ hp) _ rfl (by trop only [hk i])
