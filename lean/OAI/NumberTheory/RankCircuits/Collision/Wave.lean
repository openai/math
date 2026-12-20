/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Ideal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)


namespace Collision
omit [PlaceAPI]
variable {ε : ℝˢ}

theorem unscale {G} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {a b : ℝˢ} {ma mb} (pa : 0 < a)
    (pb : 0 < b) (e : b * a = 1) (X : V.Flag) :
    (X.scale a ma).scale b mb = X := by
  ext
  rw [Flag.cut_scale pb,Flag.cut_scale pa,← div_mul_eq_div_div,e,div_one]

lemma Rad.good (h : Rad ε) (q : Strip) : (q.slot ε).Good gR :=
  q.slot_good h.1 (by trop) h.2.2

lemma Rad.spot (h : Rad ε) (q : Strip) : Spot ε y₀ (q.slot ε) :=
  ⟨by trop, ns_std _, by trop only [h.good q]⟩

lemma width (d : Recipe) (q : Strip) :
    0 < std (halfWidth d q) ∧
    gS.v⁻¹ + 3/2 * std (halfWidth d q) ≤ std (q.D d) / 4 := by
  have a : 0 < halfWidth d q ∧ 10 * halfWidth d q < q.D d :=
    ⟨half_pos _ _, by
      change 10 * (q.δ d * (2*q.C)) < q.b * q.δ d
      simpa [mul_comm,mul_assoc,mul_left_comm] using
        mul_lt_mul_of_pos_right (show 10 * (2*q.C) < q.b by linarith [q.bank,q.clip]) (q.δ_pos d)⟩
  shadow_part ℝˢ at a
  trop +ring

end Collision

namespace Assembly.Cab
variable (d : Recipe) (q : Strip) (j : d.Run) {ε : ℝˢ}
variable {s t : Slot}

lemma page_near (h : Spot ε y₀ s) :
    (F.page d q j ε s).Nudged (F.base ε y₀ s) (3 / 2 * std (halfWidth d q)) :=
  (F.sound h).vote_nudged d q _ ε j.isLt _

lemma page_hears (h : Spot ε y₀ s) (k : Spot ε y₀ t) (χ)
    {i : z.main.X s ⟶ₕ z.main.X t}
    (link : Stage.Link gS (F.stage ε y₀ s) i (F.stage ε y₀ t))
    (cab : CabinLink z i) :
    Hears gS (F.twist χ s • F.page d q j ε s) i
      (F.twist χ t • F.page d q j ε t) :=
  (link.vote (F.sound h).toPrinted (F.sound k).toPrinted d q _ h.eps.2.1 _).smul
    (F.twist_across cab _)

lemma wavy [SQ.Passage] (h : Rad ε) (χ) :
    F.Wavy d q j ε χ (F.ideal d q j ε χ) := by
  apply Classical.epsilon_spec
  let s := q.slot ε
  have spot : Spot ε y₀ s := h.spot q
  have good : s.Good gR := h.good q
  have live : z.main.Live s := by trop
  have dim : gR.Mod (z.main.X s).dim := by rw [z.main.dim_X live]; rtrop
  obtain ⟨A,n,dark,steady⟩ := castVote (g := gS) (by trop only) (by trop only) dim
    ((F.page_near d q j spot).move (F.twist χ s))
    (Dark.of_smul _ (F.twist_hears spot χ)) (by trop only [width d q]) (by trop only)

  refine ⟨A.scale ε, ?_, ?_, ?_⟩
  · have l := (n.mono (width d q).2).scale ε
    rw [F.base_eq spot.eps, unscale (inv_pos.mpr h.1) h.1 (mul_inv_cancel₀ h.1.ne'), max_eq_left h.1.le, ← mul_div_assoc] at l
    exact l
  · intro u
    rw [Flag.cut_scale h.1]
    refine ⟨fun r => Sub.leAt_eye.mpr (steady _ (F.page_hears d q j spot spot χ
      (F.stage_rad spot r) (link_rad z live r)) _), ?_⟩
    intro c hc
    have m : gS.Mod (z.main.price (z.main.scalar c)) := by trop
    have cheap : z.main.Cheap (z.main.scalar c) := by trop
    exact Sub.leAt_eye.mpr (steady _ (F.page_hears d q j spot spot χ (F.stage_scalar spot m)
      ⟨live, live, fun hb => (z.main.br_scalar_comm live cheap hb).symm⟩) _)
  · intro m
    rw [unscale h.1 (inv_pos.mpr h.1) (inv_mul_cancel₀ h.1.ne')]
    exact dark

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
