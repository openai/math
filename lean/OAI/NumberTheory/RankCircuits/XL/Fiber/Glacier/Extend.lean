module
public import OAI.NumberTheory.RankCircuits.XL.Auto.Sect
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology

/-!
# Extending spherical sections

For a prime `q`, "away" means with trivial q-component.
Given density of positive rational matrices at q:

* A section is detected away.
* Center invariance follows from invariance under rational scalars
  and under center away.
* A would-be spherical section given on away arguments extends,
  provided covariance and away smoothness.
-/

variable {q : Primes}

/-- Detect on away arguments, up to the rational action. -/
lemma detect_away (dense : DenseRange (qrat q))
    {X : Type*} [MulAction QG X] (s : Sect X)
    (P : X → Prop) (inv : ∀ (γ : QG) x, P x → P (γ • x))
    (h : ∀ g, evG q g = 1 → P (s g))
    (g : GA) :
    P (s g) := by
  let m := evG q g
  have t : Tendsto (fun x => hereG q (m⁻¹ * x)) (𝓝 m) (𝓝 1) := by
    simpa [Function.comp_def] using ((continuous_hereG q).comp (continuous_const.mul continuous_id') :
      Continuous (fun x => hereG q (m⁻¹ * x))).tendsto m
  obtain ⟨γ,eq⟩ := dense.mem_nhds (t.eventually s.smooth)
  let k := (irat γ)⁻¹ * (g * hereG q (m⁻¹ * qrat q γ))
  have ke : evG q k = 1 := by simp [k, m]
  have e := s.equiv γ k
  unfold k at e
  rw [mul_inv_cancel_left] at e
  have z : s g = γ • s k := (eq g).symm.trans e
  rw [z]; exact inv γ _ (h k ke)

lemma zero_away (dense : DenseRange (qrat q))
    {X : Type*} [AddCommGroup X] [DistribMulAction QG X]
    (s : Sect X)
    (h : ∀ g, evG q g = 1 → s g = 0) :
    s = 0 :=
  Sect.ext (detect_away dense s (· = 0) (by rintro _ _ rfl; simp) h)

lemma ext_away (dense : DenseRange (qrat q))
    {X : Type*} [AddCommGroup X] [DistribMulAction QG X]
    {s t : Sect X}
    (h : ∀ g, evG q g = 1 → s g = t g) :
    s = t := sub_eq_zero.mp (zero_away dense _ (fun g hg => sub_eq_zero.mpr (h g hg)))

lemma centered_away (dense : DenseRange (qrat q))
    {X : Type*} [MulAction GA X] [AdSmooth X]
    (x : X)
    (away : ∀ z ∈ Subgroup.center GA, evG q z = 1 → z • x = x)
    (rat : ∀ u : ℚˣ, irat (QG.scalar u) • x = x) :
    Centered x := by
  intro z hz
  obtain ⟨u, hu⟩ := (mem_center _).mp ((GA.mem_center _).mp hz q)
  let f (g : Gq q) := hereG q (scalar (u⁻¹ * det g))
  have cf : Continuous f :=
    (continuous_hereG q).comp
      (continuous_scalar.comp (continuous_const.mul continuous_det))
  have t : Tendsto f (𝓝 (diagA u)) (𝓝 1) := by simpa [f] using cf.tendsto (diagA u)
  obtain ⟨γ, eq⟩ := dense.mem_nhds (t.eventually (AdSmooth.smooth x))
  let a := irat (QG.scalar γ.m.det)
  let b := f (qrat q γ)
  have bz : b • x = x := eq
  have ha : a ∈ Subgroup.center GA := by
    rw [GA.mem_center]
    intro r
    unfold a
    rw [evG_irat, qrat_scalar]
    exact scalar_mem_center _
  have e := away (a⁻¹ * (z * b))
    ((Subgroup.center GA).mul_mem ((Subgroup.center GA).inv_mem ha)
      ((Subgroup.center GA).mul_mem hz (hereG_mem_center _ (scalar_mem_center _))))
    (by simp [a, b, f, ← hu])
  rw [mul_smul, mul_smul, bz, inv_smul_eq_iff] at e
  exact e.trans (rat _)

private lemma cover (dense : DenseRange (qrat q)) (g : GA) :
    ∃ (γ : QG) (b : GA) (k : Kq q), evG q b = 1 ∧ g = irat γ * b * hereK q k := by
  let m := evG q g
  have t : Tendsto (fun x => x⁻¹ * m) (𝓝 m) (𝓝 1) := by
    have c : Continuous (fun x => x⁻¹ * m) := continuous_id'.inv.mul continuous_const
    simpa using c.tendsto m
  obtain ⟨γ, k, e⟩ := dense.mem_nhds
    (t ((isOpen_integral q).mem_nhds ((integral q).one_mem)))
  change kin q k = (qrat q γ)⁻¹ * evG q g at e
  exact ⟨γ, (irat γ)⁻¹ * g * (hereK q k)⁻¹, k, by simp [e], by simp [mul_assoc]⟩

variable {X : Type*} [MulAction QG X]

lemma extend_sph (dense : DenseRange (qrat q))
    (v : GA → X)
    (smooth : ∀ᶠ a in 𝓝 (1 : GA), evG q a = 1 → ∀ b, evG q b = 1 → v (b*a) = v b)
    (compat : ∀ γ b k, evG q b = 1 → qrat q γ * kin q k = 1 →
      v (irat γ * b * hereK q k) = γ • v b) :
    ∃ s : Sect X, Sph q s ∧ ∀ b, evG q b = 1 → s b = v b := by
  choose G B K h e using cover dense
  let f g := G g • v (B g)
  have val (g) (γ) (b) (k) (hb : evG q b = 1)
      (eq : g = irat γ * b * hereK q k) : f g = γ • v b := by
    let δ := (G g)⁻¹ * γ
    let l := k * (K g)⁻¹
    have eb : B g = irat δ * b * hereK q l := by
      simp only [δ, l, map_mul, map_inv]
      simpa [mul_assoc] using congrArg
        (fun x => (irat (G g))⁻¹ * x * (hereK q (K g))⁻¹)
        ((e g).symm.trans eq)
    have ep := h g
    rw [eb] at ep
    have he : qrat q δ * kin q l = 1 := by simpa [hb] using ep
    rw [show f g = G g • v (B g) from rfl, eb, compat _ _ _ hb he, ← mul_smul]
    simp [δ]
  have equiv (γ) (g) : f (irat γ * g) = γ • f g := by
    have z : irat γ * g = irat (γ * G g) * B g * hereK q (K g) := by
      simpa [mul_assoc] using congrArg (irat γ * ·) (e g)
    rw [val _ _ _ _ (h g) z, mul_smul]
  have sph (g) (k) : f (g * hereK q k) = f g := by
    apply val _ _ _ (K g * k) (h g)
    simpa [mul_assoc] using congrArg (· * hereK q k) (e g)
  have sm : ∀ᶠ a in 𝓝 (1 : GA), ∀ g, f (g*a) = f g := by
    let u a := a * hereG q (evG q a)⁻¹
    have cu : Continuous u :=
      continuous_id'.mul ((continuous_hereG q).comp (continuous_evG q).inv)
    have tu : Tendsto u (𝓝 1) (𝓝 1) := by simpa [u] using cu.tendsto 1
    have ki : ∀ᶠ a in 𝓝 (1 : GA), evG q a ∈ integral q :=
      ((isOpen_integral q).preimage (continuous_evG q)).eventually_mem
        (show evG q 1 ∈ integral q by simp)
    filter_upwards [tu.eventually smooth, ki] with a ha hi
    obtain ⟨k,hk⟩ := hi
    have ea : u a * hereK q k = a := by simp [u, ←hk]
    have eu : evG q (u a) = 1 := by simp [u]
    intro g
    rw [← ea, ← mul_assoc, sph]
    have c : Commute (u a) (hereK q (K g)) :=
      commute_hereG _ (by rw [eu]; exact Commute.one_left _)
    have eg : g * u a = irat (G g) * (B g * u a) * hereK q (K g) := by
      simpa only [mul_assoc, c.eq] using congrArg (· * u a) (e g)
    rw [val _ _ _ _ (by simp [h, eu]) eg, ha eu _ (h g)]
  refine ⟨⟨f, equiv, sm⟩, ?_, ?_⟩
  · intro k _
    exact Sect.ext fun g => sph g k
  · intro g hg
    change f g = _
    simpa using val g 1 g 1 hg (by simp)
