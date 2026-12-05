module
public import OAI.Yamabe.Fredholm.FiberTransport

namespace OAI

/-!
# Computation and continuity of transport
-/

public section
namespace Yamabe.Fredholm.SignBundle
open unitInterval Set Filter Topology

variable {B : Type*} {P : B → Type*} [TopologicalSpace B] [∀ b, Torsor ℤˣ (P b)]
    {D : SignBundle P}

variable {X : Type*}

theorem Converges.cast {l : Filter X} {f g : X → B} {s : ∀ i, P (f i)} {b b' : B} {o : P b}
    (hs : D.Converges l f s b o) (e : ∀ i, f i = g i) (h : b = b') :
    D.Converges l g (fun i => signCast P (e i) (s i)) b' (signCast P h o) := by
  have hfg := funext e; subst g; subst b'
  exact hs

theorem Converges.congr_cast {l : Filter X} {f g : X → B} {s : ∀ i, P (f i)}
    {t : ∀ i, P (g i)} {b : B} {o : P b}
    (hs : D.Converges l f s b o)
    (e : ∀ᶠ i in l, ∃ h : f i = g i, signCast P h (s i) = t i) :
    D.Converges l g t b o := by
  refine ⟨hs.admissible, ?_, hs.tends.congr' (e.mono fun _ h => h.choose), ?_⟩
  · filter_upwards [e, hs.eventually_admissible] with i he hi
    rwa [← he.choose]
  filter_upwards [e, hs.agrees] with i he hi
  rw [← he.choose_spec]

  have aux {a c : B} (h : a = c) (x : P a) : D.identify b c (signCast P h x) = D.identify b a x := by
    subst c; rfl
  exact (aux _ _).trans hi

variable {f : I → B} {s : ∀ i, P (f i)}

theorem ContinuousSection.transportBetween (hs : D.ContinuousSection f s) (hd : D.Coherent)
    (a b : I) :
    D.transportBetween f a b (s a) = s b := by
  let t := Classical.epsilon fun t => D.ContinuousSection f t
  have ht : D.ContinuousSection f t := Classical.epsilon_spec ⟨_, hs⟩
  rw [SignBundle.transportBetween]
  simp only [SignEquiv.pair_apply]
  exact congrFun ((ht.smul hd (s a /ₛ t a)).eq hs (i := a) (sdiv_smul _ _)) b

theorem ContinuousSection.along (hs : D.ContinuousSection f s) (hd : D.Coherent) :
    D.pathTransport f (s 0) = s 1 :=
  hs.transportBetween hd _ _

@[simp] theorem transportBetween_self (D : SignBundle P) (f : I → B) (a : I) (o : P (f a)) :
    D.transportBetween f a a o = o := by
  rw [transportBetween]; exact sdiv_smul _ _

namespace Coherent
variable (hd : D.Coherent)
include hd

theorem transportBetween (hf : Continuous f) (hg : ∀ i, D.admissible (f i)) (a : I) (o : P (f a)) :
    D.ContinuousSection f (fun i => D.transportBetween f a i o) := by
  obtain ⟨s, hs, rfl⟩ := lift hd f hf hg a o
  rw [funext (hs.transportBetween hd a)]
  exact hs

theorem lim_transportBetween {l : Filter X} {F : X → I → B}
    (hf : Continuous f) (hg : ∀ i, D.admissible (f i))
    (hF : ∀ᶠ x in l, Continuous (F x) ∧ ∀ i, D.admissible (F x i))
    (h : ∀ i, Tendsto (Function.uncurry F) (l ×ˢ 𝓝 i) (𝓝 (f i)))
    (a b : I) {o : P (f a)} {s : ∀ x, P (F x a)}
    (hs : D.Converges l (F · a) s (f a) o) :
    D.Converges l (F · b) (fun x => D.transportBetween (F x) a b (s x)) (f b) (D.transportBetween f a b o) := by
  refine lift_lim hd l F f h (fun x i => D.transportBetween (F x) a i (s x)) _ ?_
    (hd.transportBetween hf hg a o) a b ?_
  · exact hF.mono fun x h => hd.transportBetween h.1 h.2 a _
  · simpa only [transportBetween_self]

theorem lim_pathTransport {l : Filter X} {F : X → I → B}
    (hf : Continuous f) (hg : ∀ i, D.admissible (f i))
    (hF : ∀ᶠ x in l, Continuous (F x) ∧ ∀ i, D.admissible (F x i))
    (h : ∀ i, Tendsto (Function.uncurry F) (l ×ˢ 𝓝 i) (𝓝 (f i)))
    {o : P (f 0)} {s : ∀ x, P (F x 0)}
    (hs : D.Converges l (F · 0) s (f 0) o) :
    D.Converges l (F · 1) (fun x => D.pathTransport (F x) (s x)) (f 1) (D.pathTransport f o) :=
  hd.lim_transportBetween hf hg hF h 0 1 hs

end Coherent

section Segment

variable [AddCommGroup B] [Module ℝ B]

/-- Endpoints of the segment are related by transport whenever they're
restrictions of a section continuous over the segment. -/
theorem ContinuousSection.segmentTransport {a b : B} (hs : D.ContinuousSection f s)
    (hd : D.Coherent) (hf : f = segmentAt a b) :
    D.segmentTransport a b (signCast P (show f 0 = a by rw [hf]; simp) (s 0)) =
      signCast P (show f 1 = b by rw [hf]; simp) (s 1) := by
  subst f
  rw [SignBundle.segmentTransport, SignEquiv.trans_apply]
  have hcast {x y : B} (h : x = y) (o : P x) : signCast P h.symm (signCast P h o) = o := by
    subst y; rfl
  rw [hcast, SignEquiv.trans_apply, hs.along hd]

theorem Coherent.segmentTransport_self (hd : D.Coherent) {a : B} (ha : D.admissible a) (o : P a) :
    D.segmentTransport a a o = o := by
  have h : D.ContinuousSection (fun _ : I => a) (fun _ => o) := fun _ => hd.const ha _ _
  refine h.segmentTransport hd (a := a) (b := a) ?_
  ext t
  simp [segmentAt, ← add_smul]

variable [ContinuousAdd B] [ContinuousSMul ℝ B]

omit [∀ b, Torsor ℤˣ (P b)] in
theorem _root_.OAI.Yamabe.Fredholm.mixI_continuous (x y : B) : Continuous (segmentAt x y) := by
  unfold segmentAt
  fun_prop

theorem Coherent.lim_segmentTransport (hd : D.Coherent)
    {l : Filter X} {f g : X → B} {x y : B} {s : ∀ i, P (f i)} {o : P x}
    (hs : D.Converges l f s x o)
    (hg : Tendsto g l (𝓝 y))
    (h : ∀ t, D.admissible (segmentAt x y t))
    (hfg : ∀ᶠ i in l, ∀ t, D.admissible (segmentAt (f i) (g i) t)) :
    D.Converges l g (fun i => D.segmentTransport (f i) (g i) (s i)) y (D.segmentTransport x y o) := by
  have hc (t : I) : Tendsto (Function.uncurry fun i => segmentAt (f i) (g i))
      (l ×ˢ 𝓝 t) (𝓝 (segmentAt x y t)) := by
    have ht : Tendsto (fun p : X × I => (p.2 : ℝ)) (l ×ˢ 𝓝 t) (𝓝 (t : ℝ)) :=
      (continuous_subtype_val.tendsto t).comp tendsto_snd
    exact ((tendsto_const_nhds.sub ht).smul (hs.tends.comp tendsto_fst)).add
      (ht.smul (hg.comp tendsto_fst))
  have h0 := hs.cast (fun i => (mixI_zero (f i) (g i)).symm) (mixI_zero x y).symm
  have h1 := hd.lim_pathTransport (mixI_continuous x y) h (hfg.mono fun i e => ⟨mixI_continuous _ _,e⟩)
    hc h0
  exact h1.cast (fun i => mixI_one (f i) (g i)) (mixI_one x y)

theorem Coherent.radial (hd : D.Coherent) [TopologicalSpace X] {a : B} (o : P a)
    (ha : D.admissible a) {f : X → B} {u : Set X} (hf : ContinuousOn f u)
    (h : ∀ i ∈ u, ∀ t, D.admissible (segmentAt a (f i) t)) :
    D.ContinuousSectionOn f (fun i => D.segmentTransport a (f i) o) u := by
  intro i hi
  refine hd.lim_segmentTransport (hd.const ha _ o) (hf i hi) (h i hi) ?_
  filter_upwards [self_mem_nhdsWithin] with j hj using h j hj

theorem Coherent.segmentTransport_triangle (hd : D.Coherent) (a b c : B)
    (h : ∀ t u, D.admissible (segmentAt a (segmentAt b c t) u)) (o : P a) :
    D.segmentTransport b c (D.segmentTransport a b o) = D.segmentTransport a c o := by
  have ha : D.admissible a := by simpa using h 0 0
  have he := (on_univ_iff.mp (hd.radial o ha (mixI_continuous b c).continuousOn
      (fun i _ => h i))).segmentTransport hd (a := b) (b := c) rfl
  have hc {x y : B} (h : x = y) : signCast P h (D.segmentTransport a x o) = D.segmentTransport a y o := by
    subst y; rfl
  rwa [hc, hc] at he

end Segment

end Yamabe.Fredholm.SignBundle

end

end OAI
