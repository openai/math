module

public import OAI.NumberTheory.ShaAV.Seed.Small.API
import OAI.NumberTheory.ShaAV.Seed.SecBasic
import OAI.NumberTheory.ShaAV.Seed.SecLine

/-!
# Descending small sections to a twist

The original supply is already equivariant over the base field, for the ordinary
action. Hence in descending it, each conjugate is just a translate, by an n-torsion
point. In particular taking conjugates does not affect the pointwise metric bounds.
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Real Module

namespace SAV.SeedSmall

variable {X : AV} {F : Amb} {d : X.Defined F} {T : Twist (X.auto d)}

private lemma conjugate {f : X → ℂ} (hc : Covariant X.act F f)
    (g : AutC) (hg : Fixes g F) :
    conjFn T.actAll g f = fun x => f (x - T.coc ⟨g,hg⟩) := by
  let a : fixer F := ⟨g,hg⟩
  funext x
  rw [conjFn, ←hc g hg, T.actAll_eq hg.inv]
  have ha := T.sub_act a (T.act a⁻¹ x) 0
  rw [T.act_act_inv, sub_zero] at ha
  exact congrArg f ha.symm

private lemma covariant {f : X → ℂ} (hc : Covariant X.act F f)
    {K : Amb} (h : F ≤ K) (hs : T.Defined K 0) :
    Covariant T.actAll K f := by
  refine covariant_iff_conj.mpr fun g hg => ?_
  have e : T.coc ⟨g,hg.mono h⟩ = 0 := hs _ hg
  simp only [conjugate hc g (hg.mono h), e, sub_zero]

variable {K : Amb} [NumberField K] {n l : ℕ} {B H : ℝ}

private lemma descend_one [X.Standard]
    (hk : T.Killed n)
    (h : F ≤ K) (hs : T.Defined K 0)
    (hB : log (finrank ℚ K) + (adelicCost K + 1 + B) ≤ H)
    {f : X → ℂ} (hf : X.SmallSec n l X.act F B f) :
    f ∈ Submodule.span ℂ {t | X.SmallSec n l T.actAll F H t} := by
  refine Submodule.span_mono ?_ (mem_span_smallW_of_conj
    (ω := X.meter n l) (V := X.sec n l) h ?_ (covariant hf.cov h hs) ?_ hB)
  · exact fun _ ⟨hm,hc,hb⟩ => ⟨hm,hc,hb⟩
  · intro g j hg hj x
    rw [T.actAll_eq (hg.mul hj), T.actAll_eq hg, T.actAll_eq hj, ←T.act_mul]
    rfl
  · intro g hg
    rw [conjugate hf.cov _ hg]
    let y := T.coc ⟨g,hg⟩
    have hy : n • y = 0 := hk _
    refine ⟨X.sec_translate hy hf.mem, fun w x => ?_⟩
    have hb := hf.bound w (x-y)
    rw [AV.fee, AV.meter, smul_sub, hy, sub_zero] at hb
    exact hb

theorem descend [MetricKit] [X.Standard] [X.Algebraic]
    (supply : X.forms (n^2*l) ≤
      Submodule.span ℂ {f | X.SmallSec 1 (n^2*l) X.act F B f})
    (hk : T.Killed n)
    (h : F ≤ K) (hs : T.Defined K 0)
    (hB : log (finrank ℚ K) + (adelicCost K + 1 + B) ≤ H) :
    Submodule.span ℂ {f | X.SmallSec n l T.actAll F H f} = X.sec n l := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ hf => hf.mem)) ?_
  let D := (X.geoEquiv n l).symm.toLinearMap
  have Dapp (f : X → ℂ) (x : X) : D f x = f x / X.normer n x ^ l := rfl
  have into : X.sec n l ≤ (X.forms (n^2*l)).map D := by
    intro f hf
    exact ⟨X.geo n l f, hf, (X.geoEquiv n l).symm_apply_apply f⟩
  refine into.trans ((Submodule.map_mono supply).trans ?_)
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨f,hf,rfl⟩
  change X.SmallSec .. at hf
  have geo : X.geo n l (D f) = f := (X.geoEquiv n l).apply_symm_apply f
  refine descend_one hk h hs hB ⟨?_, ?_, ?_⟩
  · rw [X.mem_sec, geo, ← X.sec_one]
    exact hf.mem
  · intro g hg x
    rw [Dapp, Dapp, hf.cov g hg, (d hg).normer_act, map_div₀, map_pow]
  · intro w x
    rw [← X.fee_geo, geo]
    exact hf.bound w x

end SAV.SeedSmall
