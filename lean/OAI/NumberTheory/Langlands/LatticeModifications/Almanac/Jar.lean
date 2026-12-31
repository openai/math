module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Vera
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Rope
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Trim

/-!
# A jar of bites

Used for positive-area tiny plaques. Trim slightly, then invoke
the bite guarantee on the interior, with strict room on the price.
The associated rope is issued on this same aperture.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Filter _root_.Topology Anchor Link

private lemma tinier {X : Type} [GeneralizedBooleanAlgebra X] {p : X → Prop}
    (h : ∀ᶠ x in Mask.tiny, p x) :
    ∀ᶠ x in Mask.tiny, ∀ y ≤ x, y ≠ ⊥ → p y := by
  classical
  rw [Mask.eventually_tiny] at *
  intro ω
  rw [Mask.eventually_bits, eventually_atBot]
  obtain ⟨q, hq⟩ := eventually_atBot.mp ((Mask.eventually_bits _).mp (h ω))
  refine ⟨q, fun r hr x hx y hy ne => ?_⟩
  let s := Finpartition.indiscrete ne
  let t := s.extendOfLE (hy.trans (r.le hx))
  have hyt : y ∈ t.parts := s.parts_subset_extendOfLE _ (by simp [s])
  apply hq (r ⊓ t) (inf_le_left.trans hr)
  rw [Finpartition.parts_inf, Finset.mem_erase]
  exact ⟨ne, Finset.mem_image.mpr
    ⟨(x, y), Finset.mem_product.mpr ⟨hx, hyt⟩, inf_eq_right.mpr hy⟩⟩

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

lemma areaAdd : Mask.Add (fun Ω : Plaque S => area Ω) := Jordan.maskAdd_real _

private lemma spend (Ω : Plaque S) (h : 0 < area Ω) {r c : ℝ}
    (lt : r < c) :
    ∃ Λ ≤ Ω, Λ ≠ ⊥ ∧
      closure (Λ : Set (Offset S.n F)) ⊆ interior (Ω : Set (Offset S.n F)) ∧
      budget r Ω ≤ area Λ * c := by
  have near : ∀ᶠ x in 𝓝 0, 0 < area Ω - x ∧ budget r Ω < (area Ω - x)*c := by
    have t : Tendsto (fun x => area Ω - x) (𝓝 0) (𝓝 (area Ω)) := by
      simpa using tendsto_const_nhds (x := area Ω) |>.sub
        (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)
    exact (t.eventually (lt_mem_nhds h)).and
      ((t.mul_const c).eventually (lt_mem_nhds
        ((mul_lt_mul_of_pos_right lt h).trans_eq (mul_comm ..))))
  obtain ⟨d, pos, pay⟩ := Metric.eventually_nhds_iff.mp near
  obtain ⟨Λ, le, inc, length⟩ := trim Ω pos
  have q := pay (y := area (Ω \ Λ)) (by rwa [Real.dist_0_eq_abs, abs_of_nonneg (area_nonneg _)])
  have eq : area Ω - area (Ω \ Λ) = area Λ := by
    rw [sub_eq_iff_eq_add, ← areaAdd.add disjoint_sdiff_self_right, sup_sdiff_cancel_right le]
  rw [eq] at q
  refine ⟨Λ, le, ?_, inc, q.2.le⟩
  rintro rfl
  exact q.1.ne' areaAdd.bot


section
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {b : Banner l a} {n : Cradle l a} {μ : ℝ}
    (m : Manifest b n μ)

abbrev bed (n : Cradle l a) : Bower l a := ⟨n, 1⟩

include m in
lemma Manifest.bower : (bed n).Supports b :=
  ⟨m.support.root, m.support.spun⟩

lemma Manifest.opening : b.Open m.K := by
  refine ⟨?_, ?_, ?_, m.compact⟩
  · rw [← m.fit.base, ← m.fit.arm]
    exact m.fit.fit.ne
  · rw [← m.fit.shape]
    exact m.fit.fit.ordinary
  · have q := m.fit.fit.span.native
    rw [m.fit.shape, m.fit.speed] at q
    exact q

lemma volume_cont (L : Patch l) : Continuous L.volume := by
  unfold Patch.volume ClockData.contact ClockData.contactRed
  fun_prop

end
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {n : Cradle l a} {μ ε : ℝ}


/-- Resources used to prove `Master` and `Vera` in a donor. -/
structure Provision (o : Outpost B) (l : S.Scope o.p) where
  f : Fleet B.rates o.p
  rigorous : f.Rigorous
  has : f.has o.vox
  gears : B.gears = f.gears S.chassis
  shine : Shine o
  wind : Wind f l
  bite (L : Patch l) : L.Fit → L.Bite f


set_option backward.isDefEq.respectTransparency.types false in
/-- Supporting parameters. Target: earn ρ by valid stalls within Ω.
On the smaller mask Λ, bite at depth t and aperture j; the increment can
be read at shelf height h. -/
structure Jar (p : Provision o l) (m : Manifest b n μ)
    (mode : Mode (bed n)) (Ω : Plaque S) (ρ : ℝ) where
  j : ℝ
  t : ℝ
  Λ : Plaque S
  η : ℝ
  δ : ℝ
  h : ℝ
  k : ℕ
  rope : Rope p.f b m.K m.M j t Λ mode
  nibble : m.L.Nibble p.f m.d δ j η Λ t h k
  inside : closure (Λ : Set (Offset S.n F)) ⊆ interior (Ω : Set (Offset S.n F))
  covered : ρ ≤ area Λ * (m.L.volume j - η)
  slack : 0 < δ
  pos : 0 < h

lemma jars (p : Provision o l) (m : Manifest b n μ) (mode : Mode (bed n)) (hε : 0 < ε) :
    ∀ᶠ Ω in Mask.tiny, 0 < area Ω → Nonempty (Jar p m mode Ω (budget (μ-ε) Ω)) := by
  have lt : μ - ε / 2 < m.L.volume b.j := by
    rw [← m.fit.density]; linarith
  have good : ∀ᶠ j in 𝓝[<] b.j, μ - ε / 2 < m.L.volume j :=
    mem_nhdsWithin_of_mem_nhds ((volume_cont _).continuousAt.eventually (lt_mem_nhds lt))
  have jj : ∀ᶠ j in 𝓝[<] b.j, j ∈ Set.Ioo 0 b.j := Ioo_mem_nhdsLT m.fit.price.1
  obtain ⟨j, ⟨hj, ltj⟩, big⟩ := (jj.and good).exists
  have h := tinier (p.bite _ m.fit.fit _ m.pos j
    ⟨hj, ltj.trans_le m.fit.price.2⟩ _ (half_pos hε) 1 one_pos)
  filter_upwards [h] with Ω hΩ pos
  have high : μ - ε < m.L.volume j - ε / 2 := by linarith
  obtain ⟨Λ, le, ne, inc, cost⟩ := spend Ω pos high
  obtain ⟨δ, hδ, t, ht, w, hw, k, nib⟩ := hΩ Λ le ne
  obtain ⟨rope⟩ := Wind.rope p.wind p.rigorous m.opening m.bower mode m.M hj ltj ht.1 Λ
  exact ⟨⟨j, t, Λ, _, δ, w, k, rope, nib, inc, cost, hδ, hw⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
