module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotics of functions rational in real powers

We use limits after monomial rescaling (`Growth`), and their stability
under logarithmic differentiation (`Euler`) for quotients of finite linear
combinations of real powers (`Tidy`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Set Filter Topology Matrix

-- Namespace to avoid collisions
namespace ODE

def mon (r t : ℝ) : ℂ := ↑(t^r : ℝ)

namespace mon

variable {a b t : ℝ}

@[simp] lemma zero (t : ℝ) : mon 0 t = 1 := by simp [mon]

@[simp] lemma one (t : ℝ) : mon 1 t = (t:ℂ) := by simp [mon]

@[simp] lemma star (a t : ℝ) : star (mon a t) = mon a t := by simp [mon]

lemma add (ht : 0 < t) (a b : ℝ) : mon (a+b) t = mon a t * mon b t := by
  simp [mon, Real.rpow_add ht]

lemma neg (ht : 0 < t) (a : ℝ) : mon (-a) t = (mon a t)⁻¹ := by
  simp [mon, Real.rpow_neg ht.le]

lemma ne (ht : 0 < t) {a : ℝ} : mon a t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht a).ne'

lemma tendsto (ha : a < 0) : Tendsto (mon a) atTop (𝓝 0) := by
  simpa only [neg_neg, Complex.ofReal_zero] using! (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).ofReal

end mon

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {a b : ℝ} {x y : E} {f g : ℝ → E}

section

variable [NormedSpace ℂ E] [NormedSpace ℂ F]

/-- Rescaled limit at infinity. -/
def Growth (a : ℝ) (f : ℝ → E) (x : E) : Prop :=
  Tendsto (fun t => mon (-a) t • f t) atTop (𝓝 x)

namespace Growth

lemma tendsto (h : Growth a f x) :
    Tendsto (fun t => mon (-a) t • f t) atTop (𝓝 x) := h

lemma at_zero : Growth 0 f x ↔ Tendsto f atTop (𝓝 x) := by simp [Growth]

lemma lim (h : Growth 0 f x) : Tendsto f atTop (𝓝 x) := at_zero.mp h

lemma const (x : E) : Growth 0 (fun _ => x) x :=
  at_zero.mpr tendsto_const_nhds

lemma zero (a : ℝ) : Growth a (fun _ => (0:E)) 0 := by simp [Growth]

lemma unique (hf : Growth a f x) (hg : Growth a f y) : x = y :=
  tendsto_nhds_unique hf.tendsto hg.tendsto

lemma congr (hf : Growth a f x) (e : f =ᶠ[atTop] g) : Growth a g x :=
  hf.tendsto.congr' (by filter_upwards [e] with t ht; rw [ht])

lemma ne (hf : Growth a f x) (hx : x ≠ 0) : ∀ᶠ t in atTop, f t ≠ 0 := by
  filter_upwards [hf.tendsto.eventually_ne hx] with t ht he
  exact ht (by rw [he, smul_zero])

lemma shift (hf : Growth a f x) (b : ℝ) : Growth (a+b) (fun t => mon b t • f t) x :=
  hf.tendsto.congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [smul_smul, ←mon.add ht, show -(a+b)+b = -a by ring])

lemma mono (a : ℝ) (x : E) : Growth a (fun t => mon a t • x) x := by
  simpa using (const x).shift a

lemma power (a : ℝ) : Growth a (mon a) 1 := by
  simpa using mono a (1:ℂ)

lemma weaken (hf : Growth a f x) (h : a < b) : Growth b f 0 := by
  have := (mon.tendsto (sub_neg.mpr h)).smul hf.tendsto
  rw [zero_smul] at this
  exact this.congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [smul_smul, ←mon.add ht, show a-b + -a = -b by ring])

lemma le (hf : Growth a f x) (hx : x ≠ 0) (hg : Growth b f y) : a ≤ b :=
  not_lt.mp fun h => hx (hf.unique (hg.weaken h))

lemma lt (hf : Growth a f x) (hx : x ≠ 0) (hg : Growth b f 0) : a < b :=
  (hf.le hx hg).lt_of_ne (by rintro rfl; exact hx (hf.unique hg))

lemma add (hf : Growth a f x) (hg : Growth a g y) :
    Growth a (fun t => f t + g t) (x+y) := by
  simpa only [Growth, smul_add] using hf.tendsto.add hg.tendsto

lemma sub (hf : Growth a f x) (hg : Growth a g y) :
    Growth a (fun t => f t - g t) (x-y) := by
  simpa only [Growth, smul_sub] using hf.tendsto.sub hg.tendsto

lemma map (hf : Growth a f x) (L : E →L[ℂ] F) :
    Growth a (fun t => L (f t)) (L x) := by
  simpa only [Growth, Function.comp_def, map_smul] using (L.continuous.tendsto x).comp hf.tendsto

lemma smul {p : ℝ → ℂ} {c : ℂ} (hp : Growth a p c) (hf : Growth b f x) :
    Growth (a+b) (fun t => p t • f t) (c • x) :=
  (hp.tendsto.smul hf.tendsto).congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [neg_add, mon.add ht]
    simp only [smul_smul, smul_eq_mul]
    rw [mul_right_comm])

lemma const_smul (hf : Growth a f x) (c : ℂ) :
    Growth a (fun t => c • f t) (c • x) := by simpa using (const c).smul hf

lemma inv {q : ℝ → ℂ} {c : ℂ} (hq : Growth a q c) (hc : c ≠ 0) :
    Growth (-a) (fun t => (q t)⁻¹) (c⁻¹) :=
  (hq.tendsto.inv₀ hc).congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [neg_neg, smul_eq_mul, mul_inv, mon.neg ht, inv_inv])

lemma mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {f g : ℝ → A} {x y : A}
    (hf : Growth a f x) (hg : Growth b g y) :
    Growth (a+b) (fun t => f t * g t) (x*y) :=
  (hf.tendsto.mul hg.tendsto).congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, neg_add, mon.add ht])

open Asymptotics in
lemma bigO (hf : Growth a f x) :
    f =O[atTop] (fun t => t ^ a) := by
  refine isBigO_iff.mpr ⟨‖x‖+1, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    hf.tendsto.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with t ht h
  rw [norm_smul, mon.neg ht, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr (mon.ne ht))] at h
  simpa [mon, mul_comm] using h.le

end Growth
end

section

variable [NormedSpace ℝ E]
variable {f' g' : ℝ → E}

/-- Scaled derivative `t∂ₜ`, eventually. -/
def Euler (f f' : ℝ → E) : Prop :=
  ∀ᶠ t in atTop, HasDerivAt (fun s => f (t*s)) (f' t) 1

namespace Euler

lemma eventually (hf : Euler f f') :
    ∀ᶠ t in atTop, HasDerivAt (fun s => f (t*s)) (f' t) 1 := hf

lemma unique (hf : Euler f f') (hg : Euler f g') : f' =ᶠ[atTop] g' := by
  filter_upwards [hf.eventually, hg.eventually] with t h h'
  exact h.unique h'

lemma cong (hf : Euler f f') (e : f' =ᶠ[atTop] g') : Euler f g' := by
  filter_upwards [hf.eventually, e] with t h ht
  exact ht ▸ h

lemma zoom {p : ℝ → Prop} (h : ∀ᶠ t in atTop, p t) :
    ∀ᶠ t in atTop, ∀ᶠ s in 𝓝 (1:ℝ), p (t*s) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop a] with t ht
  have e : Tendsto (fun s => t*s) (𝓝 (1:ℝ)) (𝓝 t) := by
    simpa using! (continuous_const.mul continuous_id').tendsto (1:ℝ)
  filter_upwards [e.eventually (lt_mem_nhds ht)] with s hs using ha _ hs.le

lemma congr (hf : Euler f f') (e : f =ᶠ[atTop] g) : Euler g f' := by
  filter_upwards [hf.eventually, zoom e.symm] with t h ht
  exact h.congr_of_eventuallyEq ht

lemma const (x : E) : Euler (fun _ => x) (fun _ => 0) :=
  .of_forall fun _ => hasDerivAt_const _ x

lemma add (hf : Euler f f') (hg : Euler g g') :
    Euler (fun t => f t + g t) (fun t => f' t + g' t) := by
  filter_upwards [hf.eventually, hg.eventually] with t h k using h.add k

lemma sub (hf : Euler f f') (hg : Euler g g') :
    Euler (fun t => f t - g t) (fun t => f' t - g' t) := by
  filter_upwards [hf.eventually, hg.eventually] with t h k using h.sub k

lemma sub_const (hf : Euler f f') (x : E) :
    Euler (fun t => f t - x) f' := by simpa using hf.sub (const x)

lemma map [NormedSpace ℝ F] (hf : Euler f f') (L : E →L[ℝ] F) :
    Euler (fun t => L (f t)) (fun t => L (f' t)) := by
  filter_upwards [hf.eventually] with t h using L.hasFDerivAt.comp_hasDerivAt _ h

lemma mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f f' g g' : ℝ → A} (hf : Euler f f') (hg : Euler g g') :
    Euler (fun t => f t * g t) (fun t => f' t * g t + f t * g' t) := by
  filter_upwards [hf.eventually, hg.eventually] with t h k
  simpa only [mul_one] using! h.mul k

lemma inv {q q' : ℝ → ℂ} (hq : Euler q q') (hn : ∀ᶠ t in atTop, q t ≠ 0) :
    Euler (fun t => (q t)⁻¹) (fun t => (-1) * (q' t * (q t)⁻¹ * (q t)⁻¹)) := by
  filter_upwards [hq.eventually, hn] with t h ht
  simpa [sq, div_eq_mul_inv, mul_assoc] using! h.inv (by simpa)

lemma power (a : ℝ) : Euler (mon a) (fun t => a * mon a t) := by
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := (((hasDerivAt_id' (1:ℝ)).const_mul t).rpow_const
    (p := a) (.inl (by simpa using ht.ne'))).ofReal_comp
  have h : t*a*t^(a-1) = a*t^a := by
    rw [Real.rpow_sub ht, Real.rpow_one]; field_simp
  simpa only [mul_one, h, Complex.ofReal_mul] using! this

lemma id : Euler (fun t => (t:ℂ)) (fun t => (t:ℂ)) := by
  simpa [show mon 1 = _ from funext mon.one] using power 1

variable [NormedSpace ℂ E]

lemma smul {p p' : ℝ → ℂ} (hp : Euler p p') (hf : Euler f f') :
    Euler (fun t => p t • f t) (fun t => p t • f' t + p' t • f t) := by
  filter_upwards [hp.eventually, hf.eventually] with t h k
  simpa only [mul_one] using! h.smul k

lemma mono (a : ℝ) (x : E) :
    Euler (fun t => mon a t • x) (fun t => (a:ℂ) • mon a t • x) := by
  simpa [mul_smul] using (power a).smul (const x)

end Euler
end

variable [NormedSpace ℂ E] [NormedSpace ℂ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

section

variable [NormedSpace ℝ E]

/-- `Growth` with differentiated asymptotic. -/
def Jet (a : ℝ) (f : ℝ → E) (x : E) : Prop :=
  Growth a f x ∧ ∃ f', Euler f f' ∧ Growth a f' ((a:ℂ) • x)

namespace Jet

lemma congr (hf : Jet a f x) (e : f =ᶠ[atTop] g) : Jet a g x := by
  obtain ⟨hf, f', he, hd⟩ := hf
  exact ⟨hf.congr e, f', he.congr e, hd⟩

lemma weaken (hf : Jet a f x) (h : a < b) : Jet b f 0 := by
  obtain ⟨hf, f', he, hd⟩ := hf
  exact ⟨hf.weaken h, f', he, by simpa using hd.weaken h⟩

lemma zero (a : ℝ) : Jet a (fun _ => (0:E)) 0 :=
  ⟨.zero _, _, .const _, by rw [smul_zero]; exact .zero _⟩

lemma mono (a : ℝ) (x : E) : Jet a (fun t => mon a t • x) x :=
  ⟨.mono a x, _, .mono a x, (Growth.mono a x).const_smul _⟩

lemma add (hf : Jet a f x) (hg : Jet a g y) :
    Jet a (fun t => f t + g t) (x+y) := by
  obtain ⟨hf, _, he, hd⟩ := hf
  obtain ⟨hg, _, he', hd'⟩ := hg
  exact ⟨hf.add hg, _, he.add he', by rw [smul_add]; exact hd.add hd'⟩

lemma sum_zero {ι : Type*} {s : Finset ι} {p : ι → ℝ → E}
    (h : ∀ i ∈ s, Jet a (p i) 0) :
    Jet a (fun t => ∑ i ∈ s, p i t) 0 := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero (E := E) a
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma smul {p : ℝ → ℂ} {c : ℂ} (hp : Jet a p c) (hf : Jet b f x) :
    Jet (a+b) (fun t => p t • f t) (c • x) := by
  obtain ⟨hp, _, he, hd⟩ := hp
  obtain ⟨hf, _, he', hd'⟩ := hf
  refine ⟨hp.smul hf, _, he.smul he', ?_⟩
  rw [Complex.ofReal_add, add_smul, ←smul_assoc, smul_comm (b:ℂ), add_comm (_ • x)]
  exact (hp.smul hd').add (hd.smul hf)

lemma inv {q : ℝ → ℂ} {c : ℂ} (hq : Jet a q c) (hc : c ≠ 0) :
    Jet (-a) (fun t => (q t)⁻¹) (c⁻¹) := by
  obtain ⟨hq, _, he, hd⟩ := hq
  have hi := hq.inv hc
  refine ⟨hi, _, he.inv (hq.ne hc), ?_⟩
  simpa [mul_assoc, hc] using ((hd.mul hi).mul hi).const_smul (-1)

end Jet
end

/-- Generalized polynomial in positive t. -/
inductive Laurent : (ℝ → E) → Prop
  | mono (a : ℝ) (x : E) : Laurent (fun t => mon a t • x)
  | add {f g : ℝ → E} : Laurent f → Laurent g → Laurent (fun t => f t + g t)
  | congr {f g : ℝ → E} : Laurent f → (f =ᶠ[atTop] g) → Laurent g

namespace Laurent

lemma const (x : E) : Laurent (fun _ => x) := by simpa using mono 0 x

lemma map (hf : Laurent f) (L : E →ₗ[ℂ] F) : Laurent (fun t => L (f t)) := by
  induction hf with
  | mono a x => simpa using mono a (L x)
  | add _ _ ih jh => simpa using ih.add jh
  | congr _ e ih => exact ih.congr (by filter_upwards [e] with t ht; rw [ht])

lemma shift (hf : Laurent f) (a : ℝ) : Laurent (fun t => mon a t • f t) := by
  induction hf with
  | mono b x =>
    exact (mono (a+b) x).congr (by
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [mon.add ht, mul_smul])
  | add _ _ ih jh => simpa [smul_add] using ih.add jh
  | congr _ e ih => exact ih.congr (by filter_upwards [e] with t ht; rw [ht])

lemma map₂ (hf : Laurent f) {g : ℝ → F} (hg : Laurent g) (L : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    Laurent (fun t => L (f t) (g t)) := by
  induction hf with
  | mono a x => simpa using (hg.map (L x)).shift a
  | add _ _ ih jh => simpa using ih.add jh
  | congr _ e ih => exact ih.congr (by filter_upwards [e] with t ht; rw [ht])

lemma smul {p : ℝ → ℂ} (hp : Laurent p) (hf : Laurent f) :
    Laurent (fun t => p t • f t) :=
  hp.map₂ hf (LinearMap.lsmul ℂ E)

lemma normal (hf : Laurent f) :
    ∃ c : ℝ →₀ E, f =ᶠ[atTop] fun t => c.sum (fun a x => mon a t • x) := by
  induction hf with
  | mono a x =>
    exact ⟨Finsupp.single a x, .of_forall fun t => by simp⟩
  | add _ _ ih jh =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := jh
    refine ⟨c+d, ?_⟩
    filter_upwards [hc, hd] with t hc hd
    rw [hc, hd, Finsupp.sum_add_index' (by simp) (by simp [smul_add])]
  | congr _ e ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, e.symm.trans hc⟩

lemma lead [NormedSpace ℝ E] (hf : Laurent f) (hn : ¬ f =ᶠ[atTop] 0) :
    ∃ a x, x ≠ 0 ∧ Jet a f x := by
  obtain ⟨c, hc⟩ := hf.normal
  unfold Finsupp.sum at hc
  have ne : c.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hn (by simpa [h] using! hc)
  obtain ⟨a, ha, hle⟩ := Finset.exists_mem_eq_sup' ne (fun b => b)
  have hz : Jet a (fun t => ∑ b ∈ c.support.erase a, mon b t • c b) 0 := by
    refine Jet.sum_zero (fun b hb => (Jet.mono b (c b)).weaken ?_)
    obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
    exact lt_of_le_of_ne ((Finset.le_sup' (fun b => b) hb').trans hle.le) hne
  refine ⟨a, c a, Finsupp.mem_support_iff.mp ha, Jet.congr ?_ hc.symm⟩
  simpa only [← Finset.add_sum_erase _ _ ha, add_zero] using (Jet.mono a (c a)).add hz

end Laurent

/-- Rational in real powers, as germ at infinity. -/
def Tidy (f : ℝ → E) : Prop :=
  ∃ q : ℝ → ℂ, Laurent q ∧ (∀ᶠ t in atTop, q t ≠ 0) ∧ Laurent (fun t => q t • f t)

lemma Laurent.tidy (hf : Laurent f) : Tidy f :=
  ⟨_, .const 1, .of_forall fun _ => one_ne_zero, by simpa⟩

namespace Tidy

lemma const (x : E) : Tidy (fun _ => x) := (Laurent.const x).tidy

lemma power (a : ℝ) : Tidy (mon a) := by simpa using (Laurent.mono a (1:ℂ)).tidy

lemma id : Tidy (fun t => (t:ℂ)) := (funext mon.one) ▸ power 1

lemma congr (hf : Tidy f) (e : f =ᶠ[atTop] g) : Tidy g := by
  obtain ⟨q, hq, hn, h⟩ := hf
  exact ⟨q, hq, hn, h.congr (by filter_upwards [e] with t ht; rw [ht])⟩

lemma add (hf : Tidy f) (hg : Tidy g) : Tidy (fun t => f t + g t) := by
  obtain ⟨p, hp, hn, h⟩ := hf
  obtain ⟨q, hq, hn', h'⟩ := hg
  refine ⟨fun t => p t * q t, hp.smul hq, ?_, ((hq.smul h).add (hp.smul h')).congr ?_⟩
  · filter_upwards [hn, hn'] with t h h' using mul_ne_zero h h'
  · apply Eventually.of_forall; intro t
    dsimp only
    rw [smul_comm (q t), smul_add, mul_smul, mul_smul]

lemma map (hf : Tidy f) (L : E →ₗ[ℂ] F) : Tidy (fun t => L (f t)) := by
  obtain ⟨q, hq, hn, h⟩ := hf
  exact ⟨q, hq, hn, by simpa using h.map L⟩

lemma neg (hf : Tidy f) : Tidy (fun t => -(f t)) := hf.map (-LinearMap.id)

lemma sub (hf : Tidy f) (hg : Tidy g) : Tidy (fun t => f t - g t) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} {s : Finset ι} {p : ι → ℝ → E}
    (h : ∀ i ∈ s, Tidy (p i)) : Tidy (fun t => ∑ i ∈ s, p i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (0:E)
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma map₂ (hf : Tidy f) {g : ℝ → F} (hg : Tidy g) (L : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    Tidy (fun t => L (f t) (g t)) := by
  obtain ⟨p, hp, hn, h⟩ := hf
  obtain ⟨q, hq, hn', h'⟩ := hg
  refine ⟨fun t => p t * q t, hp.smul hq, ?_, ?_⟩
  · filter_upwards [hn, hn'] with t h h' using mul_ne_zero h h'
  · simpa [smul_smul, mul_comm] using h.map₂ h' L

lemma smul {p : ℝ → ℂ} (hp : Tidy p) (hf : Tidy f) :
    Tidy (fun t => p t • f t) :=
  hp.map₂ hf (LinearMap.lsmul _ _)

lemma mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {f g : ℝ → A} (hf : Tidy f) (hg : Tidy g) : Tidy (fun t => f t * g t) :=
  hf.map₂ hg (LinearMap.mul _ _)

variable [NormedSpace ℝ E]

lemma jet (hf : Tidy f) (hnz : ¬ f =ᶠ[atTop] 0) :
    ∃ a x, x ≠ 0 ∧ Jet a f x := by
  obtain ⟨q, hq, hn, h⟩ := hf
  obtain ⟨_, _, hc, hqc⟩ := hq.lead (by
    intro e; obtain ⟨_, hi, he⟩ := (hn.and e).exists; exact hi he)
  obtain ⟨_, _, hx, hpx⟩ := h.lead (fun e => hnz (by
    filter_upwards [hn, e] with t ht he using (smul_eq_zero.mp he).resolve_left ht))
  exact ⟨_, _, smul_ne_zero (inv_ne_zero hc) hx,
    ((hqc.inv hc).smul hpx).congr (by
      filter_upwards [hn] with t ht using inv_smul_smul₀ ht _)⟩

lemma lead (hf : Tidy f) (hnz : ¬ f =ᶠ[atTop] 0) :
    ∃ a x, x ≠ 0 ∧ Growth a f x := by
  obtain ⟨a, x, hx, h⟩ := hf.jet hnz
  exact ⟨a, x, hx, h.1⟩

lemma dichotomy (hf : Tidy f) (a : ℝ) :
    (∃ x, Growth a f x) ∨ ∃ b > a, ∃ x, x ≠ 0 ∧ Growth b f x := by
  by_cases hn : f =ᶠ[atTop] 0
  · exact .inl ⟨0, (Growth.zero _).congr hn.symm⟩
  obtain ⟨b, x, hx, h⟩ := hf.lead hn
  rcases lt_trichotomy b a with hlt | rfl | hgt
  · exact .inl ⟨_, h.weaken hlt⟩
  · exact .inl ⟨_, h⟩
  · exact .inr ⟨_, hgt, x, hx, h⟩

lemma inv {p : ℝ → ℂ} (hp : Tidy p) : Tidy (fun t => (p t)⁻¹) := by
  by_cases h : p =ᶠ[atTop] 0
  · exact (const (0:ℂ)).congr (by filter_upwards [h] with t ht; simp [ht])
  obtain ⟨_, _, hx, hpx⟩ := hp.lead h
  obtain ⟨q, hq, hn, h⟩ := hp
  refine ⟨_, h, ?_, hq.congr ?_⟩
  · filter_upwards [hn, hpx.ne hx] with t ht ht' using mul_ne_zero ht ht'
  · filter_upwards [hpx.ne hx] with t ht; simp [ht]

lemma growth_jet (hf : Tidy f) (hg : Growth a f x) : Jet a f x := by
  by_cases hn : f =ᶠ[atTop] 0
  · have h := (Jet.zero a).congr hn.symm
    exact hg.unique h.1 ▸ h
  obtain ⟨b, y, hy, h⟩ := hf.jet hn
  rcases (h.1.le hy hg).lt_or_eq with hlt | rfl
  · exact hg.unique (h.weaken hlt).1 ▸ h.weaken hlt
  · exact hg.unique h.1 ▸ h

lemma euler (hf : Tidy f) (hg : Growth a f x) (he : Euler f g) :
    Growth a g ((a:ℂ) • x) := by
  obtain ⟨_, _, he', h⟩ := hf.growth_jet hg
  exact h.congr (he'.unique he)

lemma euler_zero (hf : Tidy f) (hg : Tendsto f atTop (𝓝 x)) (he : Euler f g) :
    Tendsto g atTop (𝓝 0) := by
  simpa using (hf.euler (Growth.at_zero.mpr hg) he).lim

lemma converges (hf : Tidy f) (he : Euler f g) (hg : Tendsto g atTop (𝓝 y)) :
    ∃ x, Tendsto f atTop (𝓝 x) := by
  rcases hf.dichotomy 0 with ⟨x, h⟩ | ⟨a, ha, x, hx, h⟩
  · exact ⟨x, h.lim⟩
  exact (ha.not_ge ((hf.euler h he).le
    (smul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hx) (Growth.at_zero.mpr hg))).elim

end Tidy

end ODE
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
