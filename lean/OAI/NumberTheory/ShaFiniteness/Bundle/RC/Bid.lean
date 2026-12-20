module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Relax
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Diagonal

/-!
# Degree under realification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}


namespace RC

theorem sat_nn [C.FullStock] (X : C.Obj) (f : X.Sub → G.R)
    (hf : Legal f)
    (h : ∀ e : ℝ, 0 < e → ∃ U, f U ≤ₐ[2] G.ofReal e) :
    ∃ U, f U ≤ₐ[2] 0 := by
  let r (n : ℕ) : ℝ := 1 / (n+1)
  obtain ⟨U,k⟩ := diagonal X (fun n U => f U - G.ofReal (r n))
    (fun _ => by legal)
    (fun n => by
      obtain ⟨U,hu⟩ := h (r n) (by unfold r; positivity)
      refine ⟨U,fun i hi => ?_⟩
      have he : G.ofReal (r n) ≤ G.ofReal (r i) :=
        (St.cast_le ..).mpr (one_div_le_one_div_of_le (by positivity) (by gcongr))
      trop)
  refine ⟨U,tiny_of_le_real (fun e he => ?_)⟩
  obtain ⟨i,hj⟩ : ∃ i, r i < e := exists_nat_one_div_lt he
  trop only [k i,((HasSt.ofReal G _).lt (HasSt.of_up _)).mp hj,
    (HasSt.zero.le (HasSt.ofReal G _)).mp (show 0 ≤ r i by unfold r; positivity)]


/-- Any Legal observable has closed joint range at standard precision. -/
theorem Cold.Link.closed {D : Stage} [D.Strict] {P : Cold C D} {X : C.Obj} {x}
    [C.FullStock] (l : P.Link X x) (f : X.Sub → G.R) (hf : Legal f) :
    IsClosed {z : x.Cut × ℝ | ∃ U, l.cut U = z.1 ∧ HasSt (f U) z.2} := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨v,r⟩ hz
  obtain ⟨V,rfl⟩ := l.cut_surj v
  have hd U : HasSt (V.delta U) (dist (l.cut V) (l.cut U)) :=
    (l.st_gap V U).add (l.st_gap U V)
  obtain ⟨U,h⟩ := sat_nn X (fun U => max (V.delta U) (|G.ofReal r - f U|))
    (by legal)
    (fun e he => by
      obtain ⟨⟨w,s⟩,⟨U,hw,hs⟩,hk⟩ := Metric.mem_closure_iff.mp hz e he
      obtain rfl : w = _ := hw.symm
      change HasSt (f U) s at hs
      rw [Prod.dist_eq,Real.dist_eq] at hk
      exact ⟨U,(((hd U).max ((HasSt.ofReal G r).sub hs).abs).le
        (HasSt.ofReal G e)).mp hk.le⟩)
  refine ⟨U, (dist_le_zero.mp (((hd U).le HasSt.zero).mpr ?_)).symm,
    (HasSt.ofReal G r).of_approx ?_⟩ <;> trop

end RC

namespace RCPortal.Deck
variable [H.Rolls] {V : Venue K R}
  {D : Stage} {hotStage : FinPlace K → Stage}
  {M : ∀ v, (hotStage v).Motion}
  {d : Deck V D M}

variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}
  {a : R.Bundle X X'} {b : R.Bundle Y Y'}



namespace Seed

variable {F J : Contour D M} (s : d.Seed a F) (z : d.Seed b J)

/-- Standing bids for the degree of a cut. -/
def cap (u : F.obj.Cut) (r : ℝ) :=
  ∃ U, s.cold.cut U = u ∧ HasSt (a.d U) r

def deg := Relax.deg s.cap

theorem deg_bot : s.deg ⊥ = 0 := Relax.deg_bot ⟨⊥, s.cold.cut_bot, by rw [a.d_bot]; exact .zero⟩

theorem bdd : ∃ r, ∀ u e, s.cap u e → e ≤ r := by
  obtain ⟨c,b,k⟩ := s.fits.upper
  exact ⟨sts c,fun _ _ ⟨_,_,h⟩ => (h.le (has_sts b)).mpr (k _)⟩


variable [C.Compact] [D.Strict]

theorem cap_closed : IsClosed {p : F.obj.Cut × ℝ | s.cap p.1 p.2} := by
  have : Legal X' := a.legal_hot
  exact s.cold.closed (fun U => a.d U) (by legal)

theorem relax : Relax s.cap s.deg (Relax.bias s.cap) := Relax.relax_deg s.cap_closed s.bdd

theorem usc (r : ℝ) : IsClosed {u | ↑r ≤ s.deg u} := s.relax.usc s.cap_closed s.bdd r

theorem deg_bdd : ∃ r : ℝ, ∀ u, s.deg u ≤ ↑r := by
  obtain ⟨_,k⟩ := s.bdd
  exact ⟨_,fun u => s.relax.bound (k u)⟩

theorem good_top : s.deg ⊤ ≠ ⊥ := ne_bot_of_le_ne_bot WithBot.coe_ne_bot
  (s.relax.lower ⟨⊤,s.cold.cut_top,has_sts s.fits.vol⟩)


theorem lower (U) {r : ℝ} (h : G.ofReal r ≤ₐ[2] a.d U) :
    ↑(r - Relax.bias s.cap) ≤ s.deg (s.cold.cut U) := by
  obtain ⟨c,b,k⟩ := s.fits.upper
  have st := has_sts (show a.d U ≼ 1 by trop [k U, HasSt.ofReal G r])
  exact (WithBot.coe_le_coe.mpr (sub_le_sub_right
    (((HasSt.ofReal G r).le st).mpr h) _)).trans (s.relax.lower ⟨U,rfl,st⟩)


theorem two (f : X ⟶ₕ Y) (u v) (reb fee : ℝ)
    (step : ∀ {U T}, s.cold.cut U = u → z.cold.cut T = v →
      a.d U ≼ 1 → b.d T ≼ 1 →
      a.d U + b.d T + G.ofReal reb ≤ₐ[2]
        a.d (f.stop U T) + b.d (f.pass U T) + G.ofReal fee) :
    s.deg u + z.deg v + ↑reb ≤
      s.deg (u ⊓ (s.cold.map z.cold f).comap v) +
        z.deg ((s.cold.map z.cold f).map u ⊔ v) + ↑fee := by
  apply s.relax.two z.relax
  rintro _ _ ⟨U,rfl,p⟩ ⟨T,rfl,q⟩
  have le := step rfl rfl p.bdd q.bdd
  have bd : a.d (f.stop U T) ≼ 1 ∧ b.d (f.pass U T) ≼ 1 := by
    obtain ⟨_,_,k⟩ := s.fits.upper
    obtain ⟨_,_,w⟩ := z.fits.upper
    trop [k (f.stop U T),w (f.pass U T),HasSt.ofReal G reb,HasSt.ofReal G fee]
  rw [← s.cold.cut_image z.cold,← s.cold.cut_preimage z.cold,
    ← s.cold.cut_inf, ← z.cold.cut_sup]
  exact ⟨_,_,⟨_,rfl,has_sts bd.1⟩,⟨_,rfl,has_sts bd.2⟩,
    (((p.add q).add (HasSt.ofReal G reb)).le
      (((has_sts bd.1).add (has_sts bd.2)).add (HasSt.ofReal G fee))).mpr le⟩


theorem grade [R.Graded] (f : X ⟶ₕ Y) (u v) {r : ℝ} (h : a.pole b f ≤ₐ[2] G.ofReal r) :
    s.deg u + z.deg v ≤
      s.deg (u ⊓ (s.cold.map z.cold f).comap v) +
        z.deg ((s.cold.map z.cold f).map u ⊔ v) + ↑r := by
  simpa using s.two z f u v 0 r (fun {U T} _ _ _ _ => by
    rw [St.cast_zero, add_zero]
    rtrop only [h, a.grade b f U T])

end OAI.NumberTheory.ShaFiniteness.RCPortal.Deck.Seed
