module

public import OAI.Yamabe.Fredholm.ContinuousTransport
public import Mathlib.Analysis.Convex.Contractible

namespace OAI

/-!
# More sign local system tools

In particular, any coherent system admits sections over contractible spaces.
-/

public section

namespace Yamabe.Fredholm
namespace SignBundle

open Filter Topology unitInterval

variable {B : Type*} {P : B → Type*} [TopologicalSpace B] {D : SignBundle P}
    {B' : Type*} {Q : B' → Type*} [TopologicalSpace B'] {D' : SignBundle Q}
    {X : Type*}

section

variable {f : X → B} {b : B} {l : Filter X}

theorem lim_exists (hb : D.admissible b) (hg : ∀ᶠ i in l, D.admissible (f i))
    (hf : Tendsto f l (𝓝 b)) (o : P b) : ∃ s, D.Converges l f s b o :=
  ⟨fun i => (D.identify b (f i)).symm o, hb, hg, hf,
    .of_forall fun i => (D.identify b (f i)).apply_symm_apply o⟩

theorem Converges.eventually_eq {s t : ∀ i, P (f i)} {o : P b}
    (hs : D.Converges l f s b o) (ht : D.Converges l f t b o) :
    ∀ᶠ i in l, s i = t i :=
  (hs.eventually_eq_iff ht).mono fun _ h => h.mpr rfl

end

variable [∀ b, Torsor ℤˣ (P b)] [∀ b, Torsor ℤˣ (Q b)]

/-- A continuous family of isomorphisms also reflects convergence. -/
theorem lim_map_iff {l : Filter X} {f : X → B} {g : X → B'}
    {b : B} {c : B'} {s : ∀ i, P (f i)} {o : P b} {z : Q c}
    (hb : D.admissible b) (hg : ∀ᶠ i in l, D.admissible (f i)) (hf : Tendsto f l (𝓝 b))
    (m : ∀ i, P (f i) →ₛ Q (g i))
    (hm : ∀ u, D.Converges l f u b o → D'.Converges l g (fun i => m i (u i)) c z) :
    D.Converges l f s b o ↔ D'.Converges l g (fun i => m i (s i)) c z := by
  refine ⟨hm s, fun h => ?_⟩
  obtain ⟨u, hu⟩ := lim_exists hb hg hf o
  exact hu.congr (((hm u hu).eventually_eq h).mono fun i he => (m i).injective he)

section
variable [TopologicalSpace X]

/-- Sections extend along a homotopy of good bases. -/
theorem Coherent.cont_pathTransport (hd : D.Coherent) {F : X → I → B}
    (hc : Continuous (Function.uncurry F)) (hg : ∀ x t, D.admissible (F x t))
    {s : ∀ x, P (F x 0)} (hs : D.ContinuousSection (F · 0) s) :
    D.ContinuousSection (F · 1) (fun x => D.pathTransport (F x) (s x)) := by
  have h (x : X) : Continuous (F x) := hc.comp (continuous_const.prodMk continuous_id)
  intro x
  refine hd.lim_pathTransport (h x) (hg x) (.of_forall fun y => ⟨h y, hg y⟩)
    (fun t => ?_) (hs x)
  rw [← nhds_prod_eq]
  exact hc.tendsto _

variable [ContractibleSpace X]

theorem Coherent.exists_cont (hd : D.Coherent) {f : X → B}
    (hf : Continuous f) (hg : ∀ x, D.admissible (f x)) : ∃ s, D.ContinuousSection f s := by
  obtain ⟨a, ha⟩ := id_nullhomotopic X
  obtain ⟨H⟩ := ha.symm
  let F x t := f (H (t,x))
  have hc : Continuous (Function.uncurry F) :=
    hf.comp (H.continuous.comp (continuous_snd.prodMk continuous_fst))
  have ez : (F · 0) = fun _ => f a := by ext; simp [F]
  have eo : (F · 1) = f := by ext; simp [F]
  have hz : ∃ s, D.ContinuousSection (F · 0) s := by
    apply (congrArg (fun g => ∃ s, D.ContinuousSection g s) ez).mpr
    exact ⟨fun _ => Classical.ofNonempty, fun _ => hd.const (hg a) _ _⟩
  rw [← eo]
  obtain ⟨s,hs⟩ := hz
  exact ⟨_, hd.cont_pathTransport hc (fun _ _ => hg _) hs⟩

theorem Coherent.lift_contract (hd : D.Coherent) {f : X → B}
    (hf : Continuous f) (hg : ∀ x, D.admissible (f x)) (a : X) (o : P (f a)) :
    ∃ s, D.ContinuousSection f s ∧ s a = o := by
  obtain ⟨s,hs⟩ := hd.exists_cont hf hg
  exact ⟨_, hs.smul hd (o /ₛ s a), sdiv_smul _ _⟩

end

/-- Naturality of transport. -/
theorem Coherent.pathTransport_map (hd : D.Coherent) (hd' : D'.Coherent)
    {f : I → B} {g : I → B'} (hc : Continuous f) (hf : ∀ t, D.admissible (f t))
    (m : ∀ t, P (f t) → Q (g t))
    (hm : ∀ s, D.ContinuousSection f s → D'.ContinuousSection g (fun t => m t (s t))) (o : P (f 0)) :
    D'.pathTransport g (m 0 o) = m 1 (D.pathTransport f o) := by
  obtain ⟨s,hs,rfl⟩ := lift hd f hc hf 0 o
  rw [hs.along hd]
  exact (hm s hs).along hd'

variable [AddCommGroup B] [Module ℝ B]

theorem ContinuousSection.segmentTransport_apply {f : I → B} {s : ∀ t, P (f t)}
    (hs : D.ContinuousSection f s)
    (hd : D.Coherent) (hf : ∀ t, f t = segmentAt (f 0) (f 1) t) :
    D.segmentTransport (f 0) (f 1) (s 0) = s 1 :=
  hs.segmentTransport hd (funext hf)

variable [ContinuousAdd B] [ContinuousSMul ℝ B]

/-- Naturality of transport along segments.

Instantiate with e.g. `f = segmentAt a b`. To avoid dependent casts in the conclusion,
leave `o` universally quantified (e.g. `have e := hd.segmentTransport_map ...`)
and use `rw [mixI_zero,mixI_one] at e` (`simp` unreliable due to dependency).
-/
theorem Coherent.segmentTransport_map [AddCommGroup B'] [Module ℝ B']
    (hd : D.Coherent) (hd' : D'.Coherent)
    {f : I → B} {g : I → B'}
    (hf : ∀ t, f t = segmentAt (f 0) (f 1) t)
    (hg : ∀ t, g t = segmentAt (g 0) (g 1) t)
    (h : ∀ t, D.admissible (f t))
    (m : ∀ t, P (f t) → Q (g t))
    (hm : ∀ s, D.ContinuousSection f s → D'.ContinuousSection g (fun t => m t (s t))) (o : P (f 0)) :
    D'.segmentTransport (g 0) (g 1) (m 0 o) = m 1 (D.segmentTransport (f 0) (f 1) o) := by
  have hc : Continuous f := by rw [funext hf]; exact mixI_continuous _ _
  obtain ⟨s,hs,rfl⟩ := lift hd f hc h 0 o
  rw [hs.segmentTransport_apply hd hf]
  exact (hm s hs).segmentTransport_apply hd' hg

theorem Coherent.segmentTransport_symm (hd : D.Coherent) {a b : B}
    (h : ∀ t, D.admissible (segmentAt a b t)) : D.segmentTransport b a = (D.segmentTransport a b).symm := by
  let f := segmentAt a b
  have hf : ∀ t, f t = segmentAt (f 0) (f 1) t := by simp [f]
  obtain ⟨s,hs,_⟩ := lift hd f (mixI_continuous ..) h 0 Classical.ofNonempty
  have hr : D.segmentTransport (f 1) (f 0) (s 1) = s 0 := by
    suffices D.segmentTransport (f (σ 0)) (f (σ 1)) (s (σ 0)) = s (σ 1) by rwa [symm_zero, symm_one] at this
    refine (hs.comp continuous_symm).segmentTransport_apply hd ?_
    intro t
    simp only [f, symm_zero, symm_one, mixI_zero, mixI_one]
    simp [segmentAt, add_comm]
  suffices D.segmentTransport (f 1) (f 0) = (D.segmentTransport (f 0) (f 1)).symm by
    unfold f at this
    rwa [mixI_zero,mixI_one] at this
  exact SignEquiv.ext_at (s 1) ((SignEquiv.eq_symm_apply _).mpr (by rw [hr, hs.segmentTransport_apply hd hf]))

end SignBundle
end Yamabe.Fredholm

end

end OAI
