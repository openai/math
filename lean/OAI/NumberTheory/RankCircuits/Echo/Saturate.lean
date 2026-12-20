/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Swell
public import OAI.NumberTheory.RankCircuits.Echo.Diagnostic
public import OAI.NumberTheory.RankCircuits.NSA.Whisk

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Prism.Reel
open Filter
open scoped Whisk

variable {z : Station}
variable {p : HPrime} {s : Reel z p} {l h : Side z} {ε ξ η c : ℝˢ}

theorem uniformize
    (d : ∀ w, 0 < w → w ≤ c → ε ≼ w → s.Diagnostic l h 2 ε ξ η w) :
    ∀ᶠ q in Swell, ∀ w, 0 < w → w ≤ c → ε ≼ₐ[q] w → s.Diagnostic l h q ε ξ η w := by
  have hG : ⊥ < z.G := by trop
  unfold Diagnostic
  suffices ∀ᶠ q in Swell, ∀ w u v, 0 < w → w ≤ c → ε ≼ₐ[q] w →
      Cell ξ l.s h.s u v →
        Tests l h q ε η (aperture p w u) u v (l.shot (aperture p w u) u)
          (s.A w u v) (s.B w u v) (s.P w u v) from
    this.mono (fun _ k w a b c u v => k w u v a b c)
  apply swPair
  apply swPair
  apply swIntro
  intro f
  unfold Tests Side.Test gap
  whisk
  exact fun i b c n => d _ b c n _ _


end Prism.Reel

namespace Prism

open Filter

variable {z : Station}

def Illuminated (p : HPrime) (m : Scale) (l h : Side z) (q ε ξ η w : ℝˢ) :=
  ∃ s : Reel z p, s.Diagnostic l h q ε ξ η w ∧ s.Safe m l h ξ w

theorem Demonstrated.swell {p : HPrime} {m : Scale} {l h : Side z} {ε ξ η : ℝˢ}
    (dem : Demonstrated p m l h ε ξ η)
    (hp : 0 < ε) (ht : ε ≺ 1) (hm : m.Mod ε⁻¹) :
    ∀ᶠ q in Swell, Illuminated p m l h q ε ξ η (ε/q) := by
  obtain ⟨s,c,cpos,lo,d,safe⟩ := dem
  filter_upwards [swell_pos,swell_inf,swell_lt m (by trop),Reel.uniformize d] with q qp qi qm ok
  exact ⟨s,ok _ (by trop) (by trop) (by trop),safe _ (by trop) (by trop) (by trop)⟩

end Prism
end OAI.NumberTheory.RankCircuits.Square
