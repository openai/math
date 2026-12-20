module

public import OAI.NumberTheory.RankCircuits.Aero.Asset
public import OAI.NumberTheory.RankCircuits.PF.Menu

/-! # Two-level limits -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology PF

variable {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}
  (m : Mean (Rep S v na k))

def resolve (f : State S v na k → ℝ) (p : Rep S v na k) : ℝ :=
  limUnder p.f f

def rate (f : State S v na k → ℝ) : ℝ := m.avg (resolve f)

def Stable (f : State S v na k → ℝ) : Prop :=
  ∀ p : Rep S v na k, Tendsto f p.f (𝓝 (resolve f p))

/-- Quote: averaging the limits. -/
structure Quote (f : State S v na k → ℝ) (a : ℝ) : Prop where
  stable : Stable f
  rate : rate m f = a

variable {f g : State S v na k → ℝ} {a b : ℝ}

lemma Stable.bounded (h : Stable f) : Mean.Bounded (resolve f) := by
  obtain ⟨c,hc⟩ := ((Rep.range_compact h).image continuous_abs).bddAbove
  exact ⟨c, fun p => hc ⟨_, Set.mem_range_self p, rfl⟩⟩

lemma stable_of_bounded (h : ∀ p : Rep S v na k, ∃ a b, ∀ᶠ i in p.f, f i ∈ Set.Icc a b) :
    Stable f := by
  intro p
  obtain ⟨a,b,h⟩ := h p
  obtain ⟨c,-,hc⟩ := isCompact_Icc.ultrafilter_le_nhds (p.u.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨c,hc⟩


lemma Stable.quote (h : Stable f) : Quote m f (rate m f) := ⟨h,rfl⟩

lemma give {r : Rep S v na k → ℝ}
    (h : ∀ p, Tendsto f p.f (𝓝 (r p))) (e : m.avg r = a) : Quote m f a := by
  have : resolve f = r := funext fun p => (h p).limUnder_eq
  subst r
  exact ⟨h,e⟩

lemma quote (h : ∀ p : Rep S v na k, Tendsto f p.f (𝓝 a)) : Quote m f a :=
  give m h (m.const _)

lemma quote_const (a : ℝ) : Quote m (fun _ => a) a := quote m fun _ => tendsto_const_nhds

lemma menu_quote {K : Type} [Field K] {σ : K →+* L} (h : Mode σ v na k) (M : Menu S K) :
    Quote m (M.play σ) (m.avg (M.eval σ)) := give m (fun p => M.tendsto σ p h) rfl

lemma step_quote {x y : S.Site} {d : ℝ} (h : Scene.Step x y d) :
    Quote m (fun i => i.price.dist x y) d := quote m fun p => p.good.step h

variable {m}

lemma Quote.congr' (hf : Quote m f a) (h : ∀ p : Rep S v na k, f =ᶠ[p.f] g) : Quote m g a :=
  give m (fun p => (hf.stable p).congr' (h p)) hf.rate

lemma Quote.congr (hf : Quote m f a) (h : ∀ i, f i = g i) : Quote m g a :=
  funext h ▸ hf

lemma Quote.add (hf : Quote m f a) (hg : Quote m g b) :
    Quote m (fun i => f i + g i) (a + b) :=
  give m (fun p => (hf.stable p).add (hg.stable p)) (by rw [m.add,←hf.rate,←hg.rate];rfl)


lemma Quote.const_mul (hf : Quote m f a) (b : ℝ) :
    Quote m (fun i => b * f i) (b * a) :=
  give m (fun p => (hf.stable p).const_mul b)
    ((m.const_mul ..).trans (congrArg _ hf.rate))

lemma Quote.mul_const (hf : Quote m f a) (b : ℝ) :
    Quote m (fun i => f i * b) (a * b) := by simpa only [mul_comm _ b] using hf.const_mul b

lemma Quote.neg (hf : Quote m f a) :
    Quote m (fun i => -f i) (-a) := by simpa using hf.const_mul (-1)

lemma Quote.sub (hf : Quote m f a) (hg : Quote m g b) :
    Quote m (fun i => f i - g i) (a - b) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Quote.div_const (hf : Quote m f a) (b : ℝ) :
    Quote m (fun i => f i / b) (a / b) := by
  simpa only [div_eq_mul_inv] using hf.mul_const b⁻¹

lemma Quote.le' (hf : Quote m f a) (hg : Quote m g b)
    (h : ∀ p : Rep S v na k, f ≤ᶠ[p.f] g) : a ≤ b := by
  rw [← hf.rate,← hg.rate]
  exact m.mono hf.stable.bounded hg.stable.bounded fun p =>
    le_of_tendsto_of_tendsto (hf.stable p) (hg.stable p) (h p)

lemma Quote.le (hf : Quote m f a) (hg : Quote m g b) (h : ∀ i, f i ≤ g i) : a ≤ b :=
  hf.le' hg (fun _ => .of_forall h)

lemma Quote.eq (hf : Quote m f a) (hg : Quote m g b) (h : ∀ i, f i = g i) : a = b :=
  (hf.congr h).rate.symm.trans hg.rate
