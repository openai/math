module

public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.Profile.Mean
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.FocusProof

/-! # Narrow sequences of profiles -/

public section

namespace OAI.NumberTheory.Langlands

open Filter Topology

namespace Profile

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Profile supports narrowing to a point. -/
structure Narrow (g : ℕ → Profile G) (z : TimeGroup G) : Prop where
  pos (n) : 0 < (g n).mass
  support : ∀ U ∈ 𝓝 z, ∀ᶠ n in atTop, Function.support (g n) ⊆ U

variable {g : ℕ → Profile G} {z : TimeGroup G}

theorem Narrow.right (h : Narrow g z) (t : TimeGroup G) :
    Narrow (fun n => (g n).right t) (z*t) where
  pos n := by simpa only [mass_right] using h.pos n
  support U hu := by
    filter_upwards [h.support _ ((continuous_id.mul continuous_const).continuousAt hu)]
      with n hn
    intro x hx
    simpa using (show x * t⁻¹ * t ∈ U from @hn (x * t⁻¹) hx)

theorem Narrow.integral (h : Narrow g z) {a : TimeGroup G → ℝ} (ha : Continuous a) :
    Tendsto (fun n => (∫ t, g n t * a t ∂TimeGroup.kappa G) / (g n).mass)
      atTop (𝓝 (a z)) := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using
    tendsto_mass_inv_integral g z (.of_forall h.pos) h.support ha

theorem Narrow.moment_div (h : Narrow g z) :
    Tendsto (fun n => (g n).moment / (g n).mass) atTop (𝓝 z.scale) :=
  (h.integral TimeGroup.continuous_scale).congr fun _ =>
    congrArg (· / _) (by simp only [moment, TimeGroup.scale, mul_comm])

theorem Narrow.mean (h : Narrow g 1) (V : HilbRep (TimeGroup G)) (x : V) :
    Tendsto (fun n => ((g n).mass : ℂ)⁻¹ • (g n).mean V x) atTop (𝓝 x) := by
  simpa only [← Complex.ofReal_inv, Complex.coe_smul] using
    tendsto_mean V g (.of_forall h.pos) h.support x

end Profile

namespace ArithmeticIntersections.Tape.Label

open FundamentalCurve

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}

/-- Arbitrarily narrow, low-cost profiles around a given point. -/
structure Tip (l : t.Label G) (g : ℕ → Profile G) (z : TimeGroup G) : Prop
    extends Profile.Narrow g z where
  mass : Tendsto (fun n => (g n).mass) atTop (𝓝 0)
  cost : Tendsto (fun n => l.slotCost (g n) / (g n).mass) atTop (𝓝 0)
  regular (n) : l.RegularLSC (g n)
  ok (n) : l.SlotOK 0 (g n)
  thin (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ x, g n x < ε

theorem Tip.moment {g : ℕ → Profile G} {z} (h : l.Tip g z) :
    Tendsto (fun n => (g n).moment) atTop (𝓝 0) := by
  have t := h.moment_div.mul h.mass
  rw [mul_zero] at t
  exact t.congr fun n => div_mul_cancel₀ _ (h.pos n).ne'

theorem RunSetup.narrow_thin [SetupPricesAPI] (h : l.RunSetup m)
    {z} {V} (hv : V ∈ 𝓝 (z : TimeGroup G)) {ε : ℝ} (he : 0 < ε) :
    ∃ g, l.RegularLSC g ∧ l.SlotOK 0 g ∧ 0 < g.mass ∧ g.mass < ε ∧
      Function.support g.toFun ⊆ V ∧ l.slotCost g ≤ ε * g.mass ∧ (∀ x, g x < ε) :=
  h.prices.narrow_thin h.tape.pos hv he

theorem RunSetup.exists_tip [SetupPricesAPI] (h : l.RunSetup m) (z : TimeGroup G) :
    ∃ g, l.Tip g z := by
  obtain ⟨V,hV⟩ := (𝓝 z).exists_antitone_basis
  obtain ⟨_,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g reg ok pos mass supp cost thin using fun n => h.narrow_thin (hV.mem n) (hp n)
  refine ⟨g,⟨pos,?_⟩,?_,?_,reg,ok,?_⟩
  · exact fun U hu => (hV.eventually_subset hu).mono fun n => Set.Subset.trans (supp n)
  · exact squeeze_zero (fun n => (pos n).le) (fun n => (mass n).le) ht
  · exact squeeze_zero (fun n =>
      div_nonneg (h.prices.nonneg (ok n).eligible) (pos n).le)
      (fun n => (div_le_iff₀ (pos n)).mpr (cost n)) ht
  · exact fun _ he => (ht.eventually (ge_mem_nhds he)).mono
      fun n hn x => lt_of_lt_of_le (thin n x) hn

end ArithmeticIntersections.Tape.Label
end OAI.NumberTheory.Langlands
