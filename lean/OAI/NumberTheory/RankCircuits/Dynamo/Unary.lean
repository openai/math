module
public import OAI.NumberTheory.RankCircuits.Dynamo.Stationary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

@[simp] theorem soloD_self (S h r t) : D.soloD S h r t t = 0 := Pt.d_self _

namespace Anchor
variable {D} {S : V.Pt} {a : Bay} {h : Hist} {r : Row} {t u v w : ℝˢ}
variable (p : D.Anchor S a) (z : a.HasRow h r)
variable (bt : |t| ≤ horizon) (bu : |u| ≤ horizon)
variable (bv : |v| ≤ horizon) (bw : |w| ≤ horizon)
variable (e : t - u = v - w)
include p z bt bu bv bw e

/-- Distance depends only on the clock increment. -/
theorem spacing :
    D.soloD S h r t u =ₐ[tenor] D.soloD S h r v w := by
  obtain ⟨d,k,l⟩ := z.paired p.good
  have sq : D.soloD S h r t u ^ 2 =ₐ[tenor] D.soloD S h r v w ^ 2 := by
    rcases l with rfl | rfl
    · have tv : Center (ipair t v) := by simp [Center, *]
      have uv : Center (ipair u v) := by simp [Center, *]
      have vt : Center (ipair v t) := by simp [Center, *]
      have wt : Center (ipair w t) := by simp [Center, *]
      have x := p.square k tv uv
      have y := p.square k vt wt
      simp at x y
      trop [p.stationary_d k (t:=v-t) tv vt (by simp [Tilt])
        uv wt (by simp [Tilt]; trop)]

    · have vt : Center (ipair v t) := by simp [Center, *]
      have vu : Center (ipair v u) := by simp [Center, *]
      have tv : Center (ipair t v) := by simp [Center, *]
      have tw : Center (ipair t w) := by simp [Center, *]
      have x := p.square k vt vu
      have y := p.square k tv tw
      simp at x y
      trop [p.stationary_d k (t:=t-v) vt tv (by simp [Tilt])
        vu tw (by simp [Tilt]; trop)]
  xtrop

/-- Heat is affine (to high accuracy). -/
theorem heat_diff :
    D.heat S h r t - D.heat S h r u =ₐ[tenor]
      D.heat S h r v - D.heat S h r w := by
  obtain ⟨d,k,l⟩ := z.paired p.good
  have sum {x y z w : ℝˢ} (bx : |x| ≤ horizon) (by' : |y| ≤ horizon)
      (bz : |z| ≤ horizon) (bw : |w| ≤ horizon) (s : x+y=z+w) :
      D.heat S h (duetRow d 0) x + D.heat S h (duetRow d 1) y =ₐ[tenor]
      D.heat S h (duetRow d 0) z + D.heat S h (duetRow d 1) w := by
    have xy : Center (ipair x y) := by simp [Center,bx,by']
    have zw : Center (ipair z w) := by simp [Center,bz,bw]
    have a := p.price k xy
    have b := p.price k zw
    simp at a b
    trop [p.stationary_heat k xy zw (by simpa)]

  have a := sum bt bu bu bt (add_comm ..)
  rcases l with rfl | rfl
  · trop [sum bv bu bw bt (by trop)]
  trop [sum bu bv bt bw (by trop)]

end Anchor
end OAI.NumberTheory.RankCircuits.Harp.Instrument
