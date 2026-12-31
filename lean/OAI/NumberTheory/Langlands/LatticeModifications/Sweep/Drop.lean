module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.SquareMiss
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Fade
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pipe
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Twirl

/-!
# Real-axis passage of misses in a sonar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Filter Topology

variable [PricingAPI] [FadeAPI] {d : ℕ} {Y : Dial} {s : Sonar d Y}

namespace Sonar.TruePrice

lemma limit_miss (hs : s.TruePrice)
    {a b : Y.C.Obj} (f : a ⟶ b) (y : ℚ) (p : ℝ) :
    Tendsto (fun n => miss (Y.price (fade y n)) p f) atTop
      (𝓝 (miss s.base.P p ((s.hear y).h.map f))) := by
  have lim := FadeAPI.limitMiss s.base (s.see.h.map f) y p
  have cmp := miss_nat₁ s.base.P p (mapTapIso s.see y (s.hear y) rfl) f
  rw [cmp] at lim
  exact lim.congr fun n => miss_display (hs _) _ _

lemma post (hs : s.TruePrice) {P : Y.C ⟶ Y.C} {r : ℝ}
    (post : Y.Shows Y P r)
    {a b : Y.C.Obj} (f : a ⟶ b) (y : ℚ) (p : ℝ) :
    miss s.base.P p ((s.hear y).h.map (P.h.map f)) =
      r * miss s.base.P p ((s.hear y).h.map f) := by
  apply tendsto_nhds_unique (hs.limit_miss (P.h.map f) y p)
  exact ((hs.limit_miss f y p).const_mul r).congr fun n =>
    (miss_shows (post _) p f).symm

end Sonar.TruePrice


variable {X : Dial} {m : Meter} {C : Cable d X Y}

lemma Cable.Live.drop (live : C.Live s m)
    (v : X.C.Obj) (p : ℝ) :
    Tendsto (fun n => miss (X.price (fade C.t n)) p (C.α.app v)) atTop
      (𝓝 (miss s.base.P p ((s.hear C.y).h.map
        ((tap d Y.C C.t).map (C.β v))))) := by
  have cmp := miss_nat₂ s.base.P p (pipeTap d (s.hear C.y) C.t) (C.β v)
  rw [← cmp]
  exact (FadeAPI.limitMiss s.base ((s.listen C.y).h.map (C.β v)) C.t p).congr
    fun n => live.alpha v _ p

lemma Cable.Live.cover_y (live : C.Live s m)
    {g : Gate X} {k : ℝ}
    (cover : g.Covers C.α |(C.t:ℝ)| C.r k)
    (v : X.C.Obj) (p : ℝ) :
    C.r * miss s.base.P p ((s.hear C.y).h.map ((tap d Y.C C.t).map (C.β v)))
      ≤ k * g.fee v :=
  le_of_tendsto' ((live.drop v p).const_mul C.r)
    fun _ => cover _ (fade_height ..) (abs_neg _).le _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
