module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.LocalRecipe.ZoomFun
public import OAI.NumberTheory.Langlands.Length.WindowRank

/-!
# Constant bundles at ends

First part of calculus:zoom (constant data).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter MeasureTheory

universe u v

variable {I : Type u} {U : UFrame I} {C : Ac.{v}}
  [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  (R : LocalRecipe U (fun _ => C))

theorem fixed_ok (A : FB C) : R.ZoomOK (fun _ => A) := by
  obtain ⟨b,h⟩ := (isCompact_range (continuous_evlen (win 1 A))).bddAbove
  exact ⟨b, Eventually.of_forall fun _ => Eventually.of_forall fun e => h ⟨e,rfl⟩⟩

def Washes : Prop :=
  ∀ i X, R.mean i X = len C X / R.depth i 1

theorem washes_of_law (h : ∀ i, R.law i = evalLaw C) : R.Washes := by
  intro i X
  simp only [mean_apply,h,scale_apply,integral_div,integral_evlen]

variable [Serre.Available.{max u v}] {A B E : FB C}

@[instance_reducible]
def fixed : AF (FB C) (FB R.cat) :=
  R.zoomFrom (fun _ => AF.id _) R.fixed_ok

theorem fixed_mono {f : Mor A B} (h : f.StrictMono) :
    (R.fixed.map f).StrictMono :=
  R.zoomMap_mono _ _ (fun _ => f) (.of_forall fun _ => h)

theorem fixed_epi {f : Mor A B} (h : f.StrictEpi) :
    (R.fixed.map f).StrictEpi :=
  R.zoomMap_epi _ _ (fun _ => f) (.of_forall fun _ => h)

theorem fixed_short {f : Mor A B} {g : Mor B E} (h : StrictShort f g) :
    StrictShort (R.fixed.map f) (R.fixed.map g) :=
  R.zoomMap_short _ _ _ (fun _ => f) (fun _ => g) (.of_forall fun _ => h)

variable {R}

theorem Washes.len_fixed (h : R.Washes) (A : FB C) :
    len R.cat (win 1 (R.fixed A)) = len C (win 1 A) := by
  refine tendsto_nhds_unique (R.transfers (win 1 (R.fixed A))) ?_
  refine tendsto_const_nhds.congr (fun i => Eq.symm ?_)
  rw [h]
  change len C (win (R.depth i 1) A) / _ = _
  rw [(len C).win_eq,max_eq_left (R.positive i).le,
    mul_div_cancel_left₀ _ (R.positive i).ne']

theorem Washes.rk_fixed (h : R.Washes) (f : Mor A B) (d : ℝ) :
    Tendsto (fun i => (len C).rk ((win (R.depth i d)).map f) / R.depth i d)
      U.f (𝓝 ((len R.cat).rk ((win d).map (R.fixed.map f)) / d)) := by
  have b := R.transfers.rk (win d (R.fixed A)) (win d (R.fixed B))
    (fun i => (win (R.depth i d)).map f)
  refine (b.div_const d).congr (fun i => ?_)
  dsimp only [Length.rk, Length.sb]
  rw [h,← div_mul_eq_div_div, ← R.depth_eq]

theorem Washes.residue_fixed (h : R.Washes) (hc : Tendsto (fun i => R.depth i 1) U.f (𝓝 0))
    (f : Mor A B) {d : ℝ} (hd : 0 < d) :
    (len R.cat).rk ((win d).map (R.fixed.map f)) / d = (len C).winZero f := by
  have ha : Tendsto (fun i => R.depth i d) U.f (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,.of_forall (fun i => R.depth_pos i hd)⟩
    have t := hc.mul_const d
    simp only [← R.depth_eq,zero_mul] at t
    exact t
  exact tendsto_nhds_unique (h.rk_fixed f d) (((len C).tendsto_winZero f).comp ha)

theorem Washes.recession_fixed (h : R.Washes)
    (hc : Tendsto (fun i => R.depth i 1) U.f atTop)
    (f : Mor A B) {d : ℝ} (hd : 0 < d) :
    (len R.cat).rk ((win d).map (R.fixed.map f)) / d = (len C).winTop f := by
  have ha := hc.atTop_mul_const hd
  simp only [← R.depth_eq] at ha
  exact tendsto_nhds_unique (h.rk_fixed f d) (((len C).tendsto_winTop f).comp ha)

variable (R) [LocalLimitsKit.{u,v}] [SemTensor C] [TailTensor C]

@[instance_reducible]
def fixedT : TFun (FB C) (FB R.cat) :=
  R.zoomFromT (fun _ => TFun.id _) R.fixed_ok

end OAI.NumberTheory.Langlands.LocalRecipe
