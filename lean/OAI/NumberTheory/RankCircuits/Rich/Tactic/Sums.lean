module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Base
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Internal
public import OAI.NumberTheory.EllipticRank.Oracle.Sum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v
open Growth Oracle HMeasure

variable {G : Scale} {I : Obj.{u}} {D : I → Obj.{v}} {f : ∀ i, D i → G.R}
variable {μ : ∀ i, HMeasure (D i)} [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)]

/-- Premise for a binder over an internal family. Reindex and
apply to a boxed family of inputs; assert `P` of the resulting family.
Sufficient for `P` in the universal context (`Extend`) but doesn't mention
it, which can help automation. -/
@[rich_reduce] def UnderBox (D : I → Obj.{v}) (f : ∀ i, D i → G.R)
    (P : ∀ J : Obj.{max u v}, (J → G.R) → Prop) :=
  ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
    ∀ k : ∀ j, D (r j), Boxed k → P J (fun j => f (r j) (k j))

theorem UnderBox.onExtend {P} (hf : UnderBox D f P)
    (h : IsInternal D) : P _ (fun p : Extend D => f (Extend.index p) (h.slot p)) :=
  hf _ _ h.index_internal _ h.boxed_slot

namespace RichRules

@[rich] theorem reval_global (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => reval (μ i) (f i)) := by
  obtain ⟨D,rfl⟩ := hD
  obtain ⟨c,u,rfl⟩ := hμ.sections
  let hD := isInternal_arr D
  obtain ⟨r,hr⟩ := hf.onExtend hD
  refine Global.of_approx (fun i => heval (u.sec c i) (fun k => r (hD.pair i k)))
    (fun i => reval_approx _ (by legal) (fun k => ?_))
  simpa only [hD.apply_pair f] using hr (hD.pair i k)

/-- Measure integration for a varying family of domains. Summand as
reward on the extended context gives a family of menus compatible
with `offers_mix`. -/
@[rich] theorem reval_reward (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => reval (μ i) (f i)) := by
  obtain ⟨D,rfl⟩ := hD
  obtain ⟨c,u,rfl⟩ := hμ.sections
  let hD := isInternal_arr D
  obtain ⟨S,m,o⟩ := hf.onExtend hD
  refine Reward.of_menus S (fun i => mix (u.sec c i) (opack (fun k => m (hD.pair i k))))
    (fun i => offers_mix _ (fun k _ => ?_))
  have e : opack (fun j => m (hD.pair i j)) k = m (hD.pair i k) := by standardize; rfl
  simpa only [e,hD.apply_pair f] using o (hD.pair i k)

@[rich] theorem reval_penalty (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => reval (μ i) (f i)) := by
  refine (reval_reward (f := fun i k => -f i k) hD hμ hf).congr (fun i => ?_)
  have p : Penalty (f i) := by
    simpa only [hD.apply_pair f] using
      (hf.onExtend hD).pull (hD.pair i)
  simpa using reval_sub (μ i) (f := fun _ => 0) (by legal) p.legal

@[rich] theorem reval_twoway (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => reval (μ i) (f i)) := by
  exact ⟨reval_reward hD hμ (by rich), reval_penalty hD hμ (by rich)⟩

variable {P : ∀ i, HDist (D i)} {s : ∀ i, HFinset (D i)}

@[rich] theorem measure_boxed (hD : IsInternal D) (hP : Boxed P) :
    Boxed (fun i => HDist.measure (P i)) := by
  rich

@[rich] theorem count_boxed (hD : IsInternal D) (hs : Boxed s) :
    Boxed (fun i => count (s i)) := by
  rich

@[rich] theorem univ_boxed [∀ i, HFinite (D i)] (hD : IsInternal D) :
    Boxed (fun i => HFinset.univ (D i)) := by
  rich

@[rich] theorem rexpect_global [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => rexpect (P i) (f i)) :=
  reval_global hD (measure_boxed hD hP) hf

@[rich] theorem sumOn_global [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => G.sumOn (s i) (f i)) :=
  reval_global hD (count_boxed hD hs) hf

@[rich] theorem sum_global [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_global hD (univ_boxed hD) hf

@[rich] theorem rexpect_reward [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => rexpect (P i) (f i)) :=
  reval_reward hD (measure_boxed hD hP) hf

@[rich] theorem sumOn_reward [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => G.sumOn (s i) (f i)) :=
  reval_reward hD (count_boxed hD hs) hf

@[rich] theorem sum_reward [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_reward hD (univ_boxed hD) hf

@[rich] theorem rexpect_penalty [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => rexpect (P i) (f i)) :=
  reval_penalty hD (measure_boxed hD hP) hf

@[rich] theorem sumOn_penalty [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => G.sumOn (s i) (f i)) :=
  reval_penalty hD (count_boxed hD hs) hf

@[rich] theorem sum_penalty [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_penalty hD (univ_boxed hD) hf

@[rich] theorem rexpect_twoway [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => rexpect (P i) (f i)) :=
  reval_twoway hD (measure_boxed hD hP) hf

@[rich] theorem sumOn_twoway [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => G.sumOn (s i) (f i)) :=
  reval_twoway hD (count_boxed hD hs) hf

@[rich] theorem sum_twoway [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_twoway hD (univ_boxed hD) hf
