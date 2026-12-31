module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Generate
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Charges on tiny-step kills
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits
open Filter Topology
open scoped NNReal NNRat

variable {D C : TriCat.{0}} {E : Type} [AddCommMonoid E] {A : Action C E}

variable [Module ℚ≥0 E]

namespace Lift

variable {L : Lift D A} {P : Price D} {X Y Z : D} {d e : E} {r : List E} {q q' : ℚ≥0}

theorem Kill.grow (k : L.Kill (q • d) X) (le : q ≤ q') : L.Kill (q' • d) X := by
  obtain ⟨t, rfl⟩ := exists_add_of_le le
  rw [add_smul]; exact k.add _

theorem Kill.supported_base (k : L.Kill (q • d) X) : L.Supported d X := by
  obtain ⟨n, h⟩ := exists_nat_gt q
  have np := lt_of_le_of_lt (show 0 ≤ q by positivity) h
  exact ⟨n, by exact_mod_cast np,
    by simpa only [Nat.cast_smul_eq_nsmul] using k.grow h.le⟩

/-- Killed simultaneously, with a common step size. -/
def On (L : Lift D A) (r : List E) (q : ℚ≥0) : D → Prop :=
  Joint L.Kill (r.map (q • ·))

theorem on_iff : L.On r q X ↔ ∀ d ∈ r, L.Kill (q • d) X := by
  simp [On, Joint.iff_forall]

theorem On.get (h : L.On r q X) (hd : d ∈ r) : L.Kill (q • d) X := on_iff.mp h d hd

theorem On.grow (h : L.On r q X) (le : q ≤ q') : L.On r q' X :=
  on_iff.mpr fun _ hd => (h.get hd).grow le

theorem On.joint (h : L.On r q X) : Joint L.Supported r X :=
  Joint.iff_forall.mpr fun _ hd => (h.get hd).supported_base

abbrev Lens.Small (s : L.Lens) (r : List E) (q : ℚ≥0) (δ : ℝ) :=
  ∀ d ∈ r, s.Toll (q • d) δ

def Lens.Cheap (s : L.Lens) : Prop :=
  ∀ d : E, ∀ δ : ℝ, 0 < δ → ∀ᶠ q in 𝓝[>] (0 : ℚ≥0), s.Toll (q • d) δ

theorem Lens.Cheap.small {s : L.Lens} (h : s.Cheap) (r : List E) {δ} (pos : 0 < δ) :
    ∀ᶠ q in 𝓝[>] (0 : ℚ≥0), s.Small r q δ := by
  induction r with
  | nil => exact Eventually.of_forall fun _ _ hd => by cases hd
  | cons d r ih =>
    filter_upwards [h d _ pos, ih] with q hd hr using List.forall_mem_cons.mpr ⟨hd, hr⟩

theorem Lens.Small.all {s : L.Lens} {δ : ℝ} (h : s.Small r q δ) :
    ∀ d ∈ r.map (q • ·), s.Toll d δ := by simpa [Small] using h

theorem Lens.retain_on {a b δ : ℝ} (s : L.Lens) (t : D.ext X Y Z)
    (x : s.P.High a X) (z : s.P.Low b Z)
    (h : s.Small r q δ) (le : b+δ ≤ a+1) (k : L.On r q Y) :
    L.On r q X ∧ L.On r q Z :=
  s.retain_joint t x z h.all le k

variable {Q : D → ℂ} {K K' : ℝ}

/-- There is a positive step size such that the cost bound holds on objects
killed simultaneously by those steps. -/
def Controls (L : Lift D A) (P : Price D) (r : List E) (Q : D → ℂ) (K : ℝ) : Prop :=
  ∀ᶠ q in 𝓝[>] (0 : ℚ≥0), ∀ X, L.On r q X → ‖Q X‖ ≤ K * P.mass X

/-- Infinitesimal support charge norm at most K. -/
def Tiny (L : Lift D A) (P : Price D) (r : List E) (Q : D → ℂ) (K : ℝ) : Prop :=
  ∀ K', K < K' → L.Controls P r Q K'

theorem Controls.mono (h : L.Controls P r Q K) (le : K ≤ K') : L.Controls P r Q K' :=
  Eventually.mono h fun _ a X x =>
    (a X x).trans (mul_le_mul_of_nonneg_right le (P.mass_nonneg _))

theorem Controls.tiny (h : L.Controls P r Q K) : L.Tiny P r Q K :=
  fun _ le => h.mono le.le

theorem controls_of_step (hp : 0 < q) (h : ∀ X, L.On r q X → ‖Q X‖ ≤ K * P.mass X) :
    L.Controls P r Q K := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hp)] with q' le X x using h X (x.grow le)

theorem tiny_of_bound (h : ∀ X, Joint L.Supported r X → ‖Q X‖ ≤ K * P.mass X) :
    L.Tiny P r Q K :=
  (controls_of_step one_pos (fun X x => h X x.joint)).tiny

theorem Tiny.mono (h : L.Tiny P r Q K) (le : K ≤ K') : L.Tiny P r Q K' :=
  fun _ i => h _ (le.trans_lt i)

theorem Tiny.nil (h : L.Tiny P [] Q K) (X : D) : ‖Q X‖ ≤ K * P.mass X := by
  apply ge_of_tendsto (show Tendsto (fun t => t * P.mass X) (𝓝[>] K) (𝓝 (K * P.mass X)) from
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _))
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  obtain ⟨_, a⟩ := (h t ht).exists
  exact a X trivial

namespace Lens

theorem controls_narrow (s : L.Lens) (add : D.AddOn (Joint L.Supported r) Q)
    {δ : ℝ} (pos : 0 < δ) (qp : 0 < q) (toll : s.Small r q 1)
    (h : ∀ a b X, a < b → b ≤ a+δ → s.P.Ioc a b X → L.On r q X →
      ‖Q X‖ ≤ K * s.P.mass X) :
    L.Controls s.P r Q K := by
  refine controls_of_step qp (s.induction toll.all (fun X => ‖Q X‖ ≤ K * s.P.mass X) pos h ?_)
  intro _ X Y Z cut x y z hx hz
  rw [add (On.joint x) (On.joint y) (On.joint z) cut.ext, s.P.mass_split cut, mul_add]
  exact (norm_add_le ..).trans (add_le_add hx hz)

variable (s : L.Lens) {a w : ℝ}

private theorem find_width (lt : K < K') :
    ∃ w, 0 < w ∧ w < 1/2 ∧ K < K' * Real.cos (Real.pi*w) := by
  have t : Tendsto (fun w => K' * Real.cos (Real.pi*w)) (𝓝[>] 0) (𝓝 K') := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun w => K' * Real.cos (Real.pi*w)) by fun_prop).tendsto 0
  have e : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  exact (eventually_mem_nhdsWithin.and (e.and (t.eventually (lt_mem_nhds lt)))).exists

section
omit [Module ℚ≥0 E]

private theorem via_re (wp : 0 < w) (wu : w < 1/2) (nn : 0 ≤ K)
    (x : s.P.Ioc (a-w) (a+w) X)
    (b : ‖Q X‖ ≤ (K * Real.cos (Real.pi*w)) * s.P.mass X) :
    ‖Q X‖ ≤ K * turnRe a (s.P.Z X) := by
  rw [mul_assoc] at b
  exact b.trans (mul_le_mul_of_nonneg_left (s.P.cos_mul_mass_le_narrow wp wu x) nn)

private theorem from_re (nn : 0 ≤ K)
    (b : ‖Q X‖ ≤ K * turnRe a (s.P.Z X)) : ‖Q X‖ ≤ K * s.P.mass X :=
  b.trans (mul_le_mul_of_nonneg_left (((le_abs_self _).trans (abs_turnRe_le ..)).trans
    (s.P.norm_Z_le_mass _)) nn)

private theorem add_re (t : D.ext X Y Z) (eq : Q Y = Q X + Q Z)
    (bx : ‖Q X‖ ≤ K * turnRe a (s.P.Z X)) (bz : ‖Q Z‖ ≤ K * turnRe a (s.P.Z Z)) :
    ‖Q Y‖ ≤ K * turnRe a (s.P.Z Y) := by
  rw [eq, s.P.add t, turnRe_add, mul_add]
  exact (norm_add_le ..).trans (add_le_add bx bz)

end

private theorem scale_step (cheap : s.Cheap) (dw : 0 < w) (qp : 0 < q)
    {d} (dom : ∃ g ∈ r, Dom g d) :
    ∃ p : ℚ≥0, 0 < p ∧ p ≤ q ∧ s.Small r p w ∧
      ∀ X, L.On r p X → L.Kill (q • d) X := by
  obtain ⟨g, hg, n, f, e⟩ := dom
  have ev : ∀ᶠ p in 𝓝[>] (0 : ℚ≥0), p*n ≤ q := by
    have t : Tendsto (fun p : ℚ≥0 => p*n) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (show Continuous (fun p : ℚ≥0 => p*n) by fun_prop).tendsto 0
    exact t.eventually (ge_mem_nhds qp)
  have le : ∀ᶠ p in 𝓝[>] (0 : ℚ≥0), p ≤ q := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds qp)
  obtain ⟨p, p0, nle, ple, sm⟩ :=
    (eventually_mem_nhdsWithin.and (ev.and (le.and (cheap.small r dw)))).exists
  refine ⟨p, p0, ple, sm, fun X x => Kill.grow ?_ nle⟩
  rw [mul_smul, Nat.cast_smul_eq_nsmul, ← e, smul_add]
  exact (x.get hg).add _

/-- Gluing estimate with *no loss* for tiny kills. -/
theorem tiny_cover (cheap : s.Cheap) (add : D.AddOn (Joint L.Supported r) Q)
    (nn : 0 ≤ K) (dom : ∃ g ∈ r, Dom g (d+e))
    (left : L.Tiny s.P (d :: r) Q K) (right : L.Tiny s.P (e :: r) Q K) :
    L.Tiny s.P r Q K := by
  intro K' lt
  have nn' := nn.trans lt.le
  obtain ⟨w, wp, wu, k⟩ := find_width lt
  have pos : 0 < w/2 := by positivity
  obtain ⟨q, qp, td, te, l, u⟩ := (eventually_mem_nhdsWithin.and
    ((cheap d _ pos).and ((cheap e _ pos).and
      (Eventually.and (left _ k) (right _ k))))).exists
  obtain ⟨p, pp, le, sm, pq⟩ := s.scale_step cheap pos qp dom
  apply s.controls_narrow add pos pp (fun _ hg => (sm _ hg).mono (by linarith))
  intro a b X ab bw x on
  obtain ⟨Y, Z, t, y, z, yd, ze⟩ := s.split x ab.le pos.le (by linarith) td te
    (by rw [← smul_add]; exact pq X on)
  obtain ⟨yn, zn⟩ := s.retain_on t y.1 z.2 sm (by linarith) on
  have eq := add yn.joint on.joint zn.joint t
  refine s.from_re (a := a) nn' (s.add_re t eq ?_ ?_)
  · exact s.via_re wp wu nn'
      ⟨s.P.high_mono y.1 (by linarith), s.P.low_mono y.2 (by linarith)⟩ (l Y ⟨yd, yn.grow le⟩)
  · exact s.via_re wp wu nn'
      ⟨s.P.high_mono z.1 (by linarith), s.P.low_mono z.2 (by linarith)⟩ (u Z ⟨ze, zn.grow le⟩)

private theorem flat_split (add : D.AddOn (L.Supported d) Q)
    (flat : ∀ p : ℚ≥0, s.Toll (p • d) 0)
    (wp : 0 < w) (wu : w < 1/2) (nn : 0 ≤ K)
    (bound : ∀ X, L.Kill (q • d) X → ‖Q X‖ ≤ (K * Real.cos (Real.pi*w)) * s.P.mass X)
    {a b : ℝ} (ab : a < b) (bw : b ≤ a+w)
    (n : ℕ) (X) (x : s.P.Ioc a b X)
    (k : L.Kill (((n+1)*q) • d) X) :
    ‖Q X‖ ≤ K * turnRe a (s.P.Z X) := by
  have base (Y) (y : s.P.Ioc a b Y) (ky : L.Kill (q • d) Y) :=
    s.via_re (a := a) wp wu nn
      ⟨s.P.high_mono y.1 (by linarith), s.P.low_mono y.2 bw⟩ (bound Y ky)
  induction n generalizing X with
  | zero => exact base X x (by simpa using k)
  | succ n ih =>
    obtain ⟨Y, Z, t, y, z, yn, zn⟩ := s.split x ab.le le_rfl (by linarith)
      (flat (((n:ℚ≥0)+1)*q)) (flat q) (by simpa [add_mul, add_smul] using k)
    exact s.add_re t (add yn.supported_base k.supported_base zn.supported_base t)
      (ih Y (by simpa using y) yn) (base Z (by simpa using z) zn)

/-- For a ray of zero toll, the tiny norm controls the charge on the
whole support. -/
theorem tiny_flat (add : D.AddOn (L.Supported d) Q)
    (flat : ∀ p : ℚ≥0, s.Toll (p • d) 0)
    (nn : 0 ≤ K) (h : L.Tiny s.P [d] Q K) (hx : L.Supported d X) :
    ‖Q X‖ ≤ K * s.P.mass X := by
  apply ge_of_tendsto (show Tendsto (fun t => t * s.P.mass X) (𝓝[>] K) (𝓝 (K * s.P.mass X)) from
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _))
  filter_upwards [eventually_mem_nhdsWithin] with K' hK'
  have lt : K < K' := hK'
  have nn' := nn.trans lt.le
  obtain ⟨w, wp, wu, k⟩ := find_width lt
  obtain ⟨q, qp, qb⟩ := (eventually_mem_nhdsWithin.and (h _ k)).exists
  obtain ⟨m, _, km⟩ := hx
  obtain ⟨n, hn⟩ := exists_nat_ge ((m : ℚ≥0)/q)
  let p := ((n:ℚ≥0)+1)*q
  have mp : (m:ℚ≥0) ≤ p := by
    dsimp [p]
    rw [← div_le_iff₀ (show 0 < q from qp)]
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  have kp : L.Kill (p • d) X :=
    Kill.grow (by rw [Nat.cast_smul_eq_nsmul]; exact km) mp
  refine s.induction (r := [p • d]) (by simpa using (flat p).mono zero_le_one)
    (fun X => ‖Q X‖ ≤ K' * s.P.mass X) wp ?_ ?_ X ⟨kp, trivial⟩
  · intro a b Y ab bw y ky
    exact s.from_re nn' (s.flat_split add flat wp wu nn' (q := q)
      (fun Z kz => qb Z ⟨kz, trivial⟩) ab bw n Y y ky.1)
  · intro _ X Y Z cut x y z hx hz
    rw [add x.1.supported_base y.1.supported_base z.1.supported_base cut.ext,
      s.P.mass_split cut, mul_add]
    exact (norm_add_le ..).trans (add_le_add hx hz)

end Lens
end Lift
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
