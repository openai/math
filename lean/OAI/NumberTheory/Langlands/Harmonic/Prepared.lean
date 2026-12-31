module

public import OAI.NumberTheory.Langlands.PaletteTop
public import OAI.NumberTheory.Langlands.Harmonic.Sigma
public import OAI.NumberTheory.Langlands.Harmonic.Presentation
public import OAI.NumberTheory.Langlands.Hyper.TrialC
import OAI.NumberTheory.Langlands.Aug

/-!
# The cohomology ring: coefficients and realization map

Paper 3 §§22–23. This layer specializes the general palette computation to the
actual harmonic algebra and weights; it takes the site, extension by constant-label
lifts and column detection as inputs. They are explicit in `Prepared`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open LinearAlgebra.Langlands

open CompactlySupported HeckeLFunctions Arena Hyper CategoryTheory Schatten

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K) (Y : Type) [TopologicalSpace Y]
  (P : Permission (TimeGroup K))
  {C : Type 1} [SmallCategory C]

def Labels := Tens P.n H × P.Dvs Y
  deriving AddCommGroup, Module ℝ

def tensLabel : Complexif (Tens P.n H) →ₗ[ℂ] Complexif (H.Labels Y P) :=
  Complexif.map (LinearMap.inl ..)

def profLabel : P.DvsC Y →ₗ[ℂ] Complexif (H.Labels Y P) :=
  Complexif.map (LinearMap.inr ..)

/-- Use the negative sign for this label inclusion, for Chern classes. -/
def chLabel := -H.profLabel Y P

variable (N : Cutoff)

/-- Palette differential `-mult` and labeling `σ`. -/
def palette : Palette (H.B N P.n) (Complexif (H.Labels Y P)) where
  σ := (H.tensLabel Y P).comp
    ((H.sigmaB N P.n).toLinearMap.comp (Submodule.subtype _))

lemma palette_sigma (x) :
    (H.palette Y P N).σ x = H.tensLabel Y P (H.sigmaB N P.n x.val) := rfl

variable {Y P} {J : GrothendieckTopology C} (T : Trial ℝ C (H.Labels Y P))

abbrev stage := (H.palette Y P N).stage T.complex

/-- The coefficient dga (ring:coeff). -/
abbrev algebra := (H.stage N T).V

abbrev ambient (J) := (H.stage N T).ambient J

abbrev top (J) := (H.stage N T).top J

abbrev diagonal (J) := (H.stage N T).diagonal J

variable {T}

/-- Complex Chern class, for site J. It's the negative reduced boundary for a
profile label (computed in the complexified trial), placed in coefficient degree one. -/
abbrev c₁ (g : T.Good J) :=
  ((H.stage N T).mark g.complex).comp (H.chLabel Y P)

lemma c₁_apply (g : T.Good J) (b) :
    H.c₁ N g b = (H.stage N T).mark g.complex (H.chLabel Y P b) :=
  by unfold c₁; rw [LinearMap.comp_apply]

lemma c₁_diagonal (g : T.Good J) (b) :
    H.c₁ N g b ∈ H.diagonal N T J := by
  rw [c₁_apply]
  exact (H.palette Y P N).diagonal_mark g.complex _

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (d₀ : C_c(Y, ℝ) →ₗ[ℝ] ℝ) (d : C_c(Y, ℂ) →ₗ[ℂ] ℂ) (P)

/-- The balanced labels (weight zero). -/
def balanced : Submodule ℝ (H.Labels Y P) :=
  LinearMap.ker ((wtT H.quat).toLinearMap.comp (.fst ..) - (wtP H d₀ P).comp (.snd ..))

lemma mem_balanced (x) :
    x ∈ H.balanced P d₀ ↔ wtT H.quat x.1 = wtP H d₀ P x.2 :=
  sub_eq_zero

abbrev balancedC := Trial.complexSub (H.balanced P d₀)

lemma label_match (t h) :
    H.tensLabel Y P t - H.chLabel Y P h ∈ H.balancedC P d₀ ↔
      wtTC H.quat t = H.wtPC d₀ h := by
  rw [wt_match]
  let x : Complexif (H.Labels Y P) := ⟨(t.re,h.re), (t.im,h.im)⟩
  have : H.tensLabel Y P t - H.chLabel Y P h = x := by
    rw [chLabel,LinearMap.neg_apply, sub_neg_eq_add]
    apply Complexif.ext
    · exact Prod.ext (add_zero _) (zero_add _)
    · exact Prod.ext (add_zero _) (zero_add _)
  rw [this]
  exact and_congr (mem_balanced ..) (mem_balanced ..)

lemma palette_match (x h) :
    H.chLabel Y P h - (H.palette Y P N).σ x ∈ H.balancedC P d₀ ↔
      H.wtR P.n (H.toR N P.n x.val) = H.wtPC d₀ h := by
  rw [← neg_mem_iff, neg_sub, palette_sigma, label_match,H.wt_sigmaB x.prop]

lemma palette_weight_zero [Nontrivial H] (t : H.MixedTrace) (x) :
    (H.palette Y P N).σ x ∈ H.balancedC P d₀ ↔ H.toR N P.n x.val = 0 := by
  have m := H.palette_match P N d₀ x 0
  rw [map_zero,zero_sub,neg_mem_iff,map_zero] at m
  rw [m]
  exact ⟨fun h => H.wtR_inj t ((H.toR ..).homog x.prop)
    ((H.R P.n).gr.piece 2).zero_mem (by rw [h,map_zero]), fun h => by rw [h,map_zero]⟩

variable {P}

/-- Input to the ring computation. `d₀`, `d` are unary degree, real and complex. -/
structure Prepared (H : Harmonic K) (d₀ : C_c(Y, ℝ) →ₗ[ℝ] ℝ)
    (d : C_c(Y, ℂ) →ₗ[ℂ] ℂ) (J : GrothendieckTopology C)
    (T : Trial ℝ C (H.Labels Y P)) : Prop where
  whole : Whole J
  good : T.Good J
  abundant : T.Abundant J
  fibers : T.Fibers J
  solve : Nonempty (T.Solve (H.balanced P d₀))
  detected : T.Detected J (H.balanced P d₀)
  trace : H.MixedTrace
  nontrivial : Nontrivial H
  presented : H.Presented
  compat (f) : d (ccOfReal f) = d₀ f

namespace Prepared
variable {H N d₀ d} (p : H.Prepared d₀ d J T)
include p

lemma input (N) :
    (H.palette Y P N).Input T.complex J (H.balancedC P d₀) (H.toR N P.n) :=
  letI := p.nontrivial
  { good := p.good.complex
    detected := p.detected.complex
    solve := ⟨p.solve.some.complex⟩
    augmented := ⟨(H.R_generates P.n).augment (fromPow fun _ => H.q.augHom)⟩
    presents := let ⟨v,_⟩ := p.presented N P.n; ⟨v⟩
    sep := H.separates_R _
    weight_zero := H.palette_weight_zero _ _ _ p.trace }

lemma match_iff (N x h) :
    H.chLabel Y P h - (H.palette Y P N).σ x ∈ H.balancedC P d₀ ↔
      H.Kernel d h (H.toR N P.n x.val) := by
  rw [H.palette_match,H.kernel_iff_weight _ _ p.compat ((H.toR ..).homog x.prop)]

/-- Realization map identifying the model with the top filtration. -/
abbrev play (p : H.Prepared d₀ d J T) (N) := (p.input N).image

end Prepared

/-- Profiles with trace-class graph operators (see `Prepared.mem_traceable`). -/
def traceable (P : Permission (TimeGroup K)) (d : C_c(Y, ℂ) →ₗ[ℂ] ℂ) :
    Submodule ℂ (P.DvsC Y) where
  carrier := {h | ∃ x, H.Kernel d h x}
  zero_mem' := ⟨_, H.kernel_zero d⟩
  add_mem' := fun ⟨_,hx⟩ ⟨_,hy⟩ => ⟨_,hx.add hy⟩
  smul_mem' c _ := fun ⟨_,hx⟩ => ⟨_,hx.smul c⟩

namespace Prepared
variable {H N d₀ d} (p : H.Prepared d₀ d J T)

include p in
lemma mem_traceable (h) :
    h ∈ H.traceable P d ↔ ∀ r, IsTraceClass (graphOp H (P.edgeC Y r h)) :=
  H.exists_kernel_iff d p.trace h

/-- Extension of the realization by adjoining divisor variables. -/
abbrev polynomial (N) (U : Submodule ℂ (P.DvsC Y)) :=
  (p.input N).poly ((H.chLabel Y P).comp U.subtype)

end Prepared
end OAI.NumberTheory.Langlands.Harmonic
