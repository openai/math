/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Sport
public import OAI.NumberTheory.RankCircuits.Assembly.Gust

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq St Filter SQ Collision Ballet

namespace Cab

def Stadium (F : Cab z) (G : Gear z.rankR) (ε : ℝˢ) (K : ℝ) : Prop :=
  ∀ d q χ R, Entrance (ε:=ε) d q F R →
    ∃ T, Exit d q F G χ K R T

variable {ε : ℝˢ} {F : Cab z} (G : Gear z.rankR) (d : Recipe) (q : Strip)

lemma quota_mono {k K} (i : k ≤ K)
    (h : (F.dance G d q ε).Quota (z.torque.body (q.slot ε) 0) k) :
    (F.dance G d q ε).Quota (z.torque.body (q.slot ε) 0) K := by
  have e := mul_le_mul_of_nonneg_right i (q.premium_pos d).le
  exact ⟨fun j lo hi => let ⟨R,g,c⟩ := h.gate j lo hi; ⟨R,g,c.mono e⟩,
    fun j lo hi => (h.ramp j lo hi).mono e,
    fun j s hi f => (h.jitter j s hi f).mono e⟩

lemma dance_packs (F : Cab z) (p : Pace ε) :
    (F.dance G d q ε).Packs (z.main.G.res gS.v) :=
  F.showPlay_packs d q
    ⟨p.eps,ns_std _,by trop only [p.site q]⟩
    ⟨p.eps,ns_std _,by trop only [p.site q]⟩

lemma dance_floor (z : Archive) (p : Pace ε) :
    Ballet.Floor z.torque.roof (z.main.X (q.slot ε)) ε := by
  refine ⟨p.1,by trop only [p],by trop only [p],by trop only,?_,?_,?_⟩ <;>
    rw [z.main.dim_X (by trop only [p.site q])] <;> rtrop only [p.site q]

theorem Lit.stadium [Passage] [PassagePlus] (b : Ballet.Theorem)
    (r : F.Lit) (c : F.Choreography) :
    ∀ᶠ ε in Slow, ∃ K : ℝ, 1 ≤ K ∧ F.Stadium G ε K := by
  have choreo := c G
  filter_upwards [r.flight,choreo] with ε f h
  obtain ⟨k,pk,h⟩ := h
  obtain ⟨K,pK,t⟩ := b G.m (one_pos.trans_le G.hm) (max k wingK)
    (pk.trans (le_max_left ..))
  refine ⟨K+overhead z,by linarith [(over_bounds z).1],?_⟩
  intro d q χ R r₀
  have per := t (F.dance G d q ε) (z.torque.body (q.slot ε) 0)
    (dance_floor q z f.pace) (dance_packs G d q F f.pace)
    (f.angle q d G (le_max_right ..)) (quota_mono G d q (le_max_left ..) (h d q))
  exact exists_exit f.pace d q F G χ K per R r₀
