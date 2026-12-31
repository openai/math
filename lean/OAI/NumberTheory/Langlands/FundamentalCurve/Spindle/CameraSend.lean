module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CarrierWave

/-!
# Pair signal equations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons} {w v : Tree}

namespace Drift

def sub (d : Drift M I w) (e : v.pos → w.pos) : Drift M I v :=
  ⟨fun i => d.phase i ∘ e,fun i => d.scale i ∘ e⟩

lemma Follows.sub {d : Drift M I w} {p} (h : d.Follows U p) (e : v.pos → w.pos) :
    (d.sub e).Follows U (p ∘ e) :=
  ⟨fun _ => h.lim_phase _,fun _ => h.lim_scale _⟩

lemma follows_still (U : UFrame I) (p : Phase M w) :
    (still p).Follows U p :=
  ⟨fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds⟩

end Drift

namespace Camera
variable (a : Camera U Λ H)

lemma left (d : Drift M I (w.pair v)) (x i) :
    a.send d x i ∘ Sum.inl =
      a.send (w := w) (d.sub Sum.inl) (x ∘ Tree.fst) i := rfl

lemma right (d : Drift M I (w.pair v)) (x i) :
    a.send d x i ∘ Sum.inr =
      a.send (w := v) (d.sub Sum.inr) (x ∘ Tree.snd) i := rfl

lemma leaf (d : Drift M I .leaf) (x i) :
    a.send d x i =
      wave (a.band i) (d.phase i ()) (d.scale i ()) (fun j => x ((),j)) := by
  funext k
  change ∑ j, a.band i k j • d.scale i () • x ((),j) • (d.phase i ()).val =
    d.scale i () • (∑ j, a.band i k j * x ((),j)) • (d.phase i ()).val
  rw [Finset.sum_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_smul,smul_comm _ (d.scale i ())]

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
