/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HMeasure
set_option synthInstance.maxSize 4096

variable {G g : Scale} {I : NSA.Obj}

theorem budget_reval (μ : HMeasure I) [SlimSupport μ]
    [G.ModMass μ] [g.ModMass μ] {f : I → G.R}
    (b : ∀ i ∈ supp μ, g.Mod (f i))
    (hf : Legal f := by legal) :
    g.Mod (reval μ f) := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  have h := reval_approx_on μ (by legal) ha
  have bm := heval_mod μ (G:=g) (f:=ieval a) (by legal)
    (fun i hi => by rtrop only [ha i hi,b i hi])
  rtrop only [h,bm]

theorem budget_sumOn (s : HFinset I)
    [G.Light s] [g.Light s] {f : I → G.R}
    (b : ∀ i ∈ s, g.Mod (f i))
    (hf : Legal f := by legal) :
    g.Mod (Scale.sumOn s f) :=
  budget_reval (count s) (by simpa) hf

theorem budget_sum
    [G.Small I] [g.Small I] {f : I → G.R}
    (b : ∀ i, g.Mod (f i))
    (hf : Legal f := by legal) :
    g.Mod (Scale.sum f) :=
  budget_sumOn _ (fun i _ => b i) hf

end OAI.NumberTheory.RankCircuits.Square
