module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.TransmitterAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PairScalar
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Broadcasting to pad sensors

First half of the transmitter proof; quantitative use of the pairing.
From a fixed positive lower bound on the pairing we get detection
**for every sensor** (in the sense of the pairing pad estimate)
for a suitable program. This does not yet package ordinary arrows
from the one-wire seed as pad sensors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

universe u v

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {s t : Format}

lemma Gap.weaken {C : TriCat.{0}} {P : Price C} {X Y : C.ac} {f : Mor X Y} {e e' : ℝ}
    (h : Gap P f e) (le : e ≤ e') : Gap P f e' := ⟨h.1.trans le, h.2.trans le⟩

section pad

variable {b c : Base S} {x : Station b s} {y : Station c t}

private lemma wkPos {d : Pad x y} {e e'} (h : d.Positive e) (le : e ≤ e') :
    d.Positive e' := fun j => by
  obtain ⟨u,hu⟩ := h j
  exact ⟨u, ⟨fun i => (hu.epi i).trans le, fun i => (hu.mask i).trans le⟩, hu.pos⟩

/-- Program criterion: every pad sensor detects a charge via
a low-cut difference. -/
def Pad.Sends (d : Pad x y) (χ : b.cat → ℂ) (a ε e : ℝ) (q : Program y.box) : Prop :=
  ∀ z, d.Sensor q z ε →
    Gap x.price z.arrow e ∧ Gap x.price (x.seed.composite q z.arrow) e ∧
    a ≤ ‖χ (low x.price (x.seed.composite q z.arrow)) - χ (low x.price z.arrow)‖

private lemma fromVoice {d : Pad x y} {M : ℝ} (est : Estimates x y M)
    {u : d.Req} {χ : b.cat → ℂ} {r : b.cat → ℝ}
    (hr : ∀ X Y, |r X - r Y| ≤ ‖χ X - χ Y‖) (cr : IsCharge r)
    (q : Voice y) {a ε e e' R : ℝ} (duo : d.Duplex e') (small : e' ≤ ε)
    (hu : d.Partial u e') (track : d.swap.Tracks q.run e')
    (hR : 0 < R) (bd : ∀ X, |r X| ≤ R * x.price.mass X)
    (hit : 2 * a ≤ |r (q.low x u)|)
    (loss : M * ε ≤ e) (budget : R * (M * ε) ≤ a) :
    d.Sends χ a ε e q.run.p := by
  let r' X := r X / R
  have charge : IsCharge r' := by
    intro A X B t
    exact (congrArg (· / R) (cr t)).trans (add_div ..)
  have bound (X) : |r' X| ≤ x.price.mass X := by
    simp only [r', abs_div, abs_of_pos hR]
    exact (div_le_iff₀' hR).mpr (bd _)
  intro z hz
  obtain ⟨gap,gap',h⟩ := est.sensor d q.run q.sound charge bound
    ⟨duo.nonneg.trans small, wkPos duo.left small, wkPos duo.right small⟩
    (fun j => (track j).trans (mul_le_mul_of_nonneg_left small (by norm_num)))
    (show d.Partial u ε from
      ⟨⟨fun i => (hu.epi i).trans small, fun i => (hu.mask i).trans small⟩, hu.pos⟩) hz
  refine ⟨gap.weaken loss,gap'.weaken loss,le_trans ?_ (hr ..)⟩
  suffices le : |r (q.low x u) - d.sensor q.run.p z r| ≤ a by
    change a ≤ |d.sensor q.run.p z r|
    linarith [abs_sub_abs_le_abs_sub (r (q.low x u)) (d.sensor q.run.p z r)]
  simp only [r', Pad.sensor, ← sub_div, abs_div, abs_of_pos hR] at h
  exact ((div_le_iff₀' hR).mp h).trans budget

private lemma sendsSession [QuantAPI] [TensorMeasured S]
    {M K a ε e : ℝ} (w : Works s t M) (hK : 0 < K)
    (loss : M * ε ≤ e) (budget : 8 * K * (M * ε) ≤ a)
    {g : Session x y} (ok : g.Good) (small : g.err 0 ≤ ε)
    {χ : b.cat → ℂ} {r : b.cat → ℝ} {p : c.cat → ℝ} {k l}
    (hr : ∀ X Y, |r X - r Y| ≤ ‖χ X - χ Y‖)
    (hx : Quotes g.bank x r k) (hy : Quotes g.bank y p l)
    (hk : k ≤ K) (hl : l ≤ K)
    (hit : 5 * K * a ≤ |g.pair r p|) :
    ∃ q : Program y.box, len S q.bat = 1 ∧ (g.pad 0).Sends χ a ε e q := by
  obtain ⟨u,hu⟩ := ok.requests 0
  obtain ⟨q,hq⟩ := ok.swap.chord hy
  have sub : |g.pair r p - q.sample x l u r| ≤ K * a := by
    rw [abs_sub_comm]
    refine (ok.sample_error w hx hq hu).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left budget hK.le)
    have := hx.1
    have := hy.1
    have := w.1
    have := ok.nonneg 0
    calc
      _ ≤ 8 * K * K * M * ε := by gcongr
      _ = _ := by ring
  have le : 4 * a ≤ |r (q.plus.low x u)| + |r (q.minus.low x u)| := by
    apply le_of_mul_le_mul_left _ hK
    have : |q.sample x l u r| ≤
        K * (|r (q.plus.low x u)| + |r (q.minus.low x u)|) := by
      rw [Chord.sample, abs_mul, abs_of_nonneg hy.1]
      exact mul_le_mul hl (abs_sub ..) (abs_nonneg _) hK.le
    linarith [abs_sub_abs_le_abs_sub (g.pair r p) (q.sample x l u r)]
  obtain ⟨v,tr,hv⟩ : ∃ v : Voice y, (g.pad 0).swap.Tracks v.run (g.err 0) ∧
      2 * a ≤ |r (v.low x u)| := by
    by_cases h : 2 * a ≤ |r (q.plus.low x u)|
    · exact ⟨q.plus,hq.plus 0,h⟩
    · exact ⟨q.minus,hq.minus 0,by linarith⟩
  obtain ⟨cr,bd⟩ := hx.range
  refine ⟨_, v.sound.battery,
    fromVoice (w.2 ok.left ok.right) hr cr v (ok.ok 0).toDuplex small hu tr
      (by positivity) (fun X => (bd X).trans ?_) hv loss budget⟩
  exact mul_le_mul_of_nonneg_right (by gcongr) (x.price.mass_nonneg X)

end pad

namespace Deal

variable {M : Type} [GeneralizedBooleanAlgebra M] {bank : Bank S}
  {x : Hall.{u} S} {y : Hall.{v} S} {d : Deal x y M}
  {g : Booth x} {h : Booth y} {I : Type} [Finite I]
  {χ : x.cat → ℂ} {ψ : y.cat → ℂ} {u : I → Sensor x.toBase}
  {Ω : M} {p : Finpartition Ω}

private lemma four_way {a b c d v : ℝ} (h : 4 * v ≤ a + b + (c + d)) :
    v ≤ a ∨ v ≤ b ∨ v ≤ c ∨ v ≤ d := by
  by_contra! z
  obtain ⟨_,_,_,_⟩ := z
  linarith

private lemma sends [QuantAPI] [TensorMeasured S]
    {K c B ε V a e : ℝ}
    (r : Receiver bank d g h χ ψ u p K c B ε)
    (w : Works g.shape h.shape V) (hK : 0 < K)
    (gap : 4 * (5 * K * a) ≤ c) (loss : V * ε ≤ e) (budget : 8 * K * (V * ε) ≤ a) :
    ∃ q : Program h.station.box,
      len S q.bat = 1 ∧ (d.pad g h p).Sends χ a ε e q := by
  obtain ⟨k,l,hk,hl,qx,qy⟩ := r.quote
  have law := r.accounts.law g h r.left r.right
  obtain ⟨π,hπ,eq⟩ := law.refine Ω p
  subst p
  have h₁ (X Y) : |cr χ X - cr χ Y| ≤ ‖χ X - χ Y‖ :=
    Complex.abs_re_le_norm (χ X - χ Y)
  have h₂ (X Y) : |ci χ X - ci χ Y| ≤ ‖χ X - χ Y‖ :=
    Complex.abs_im_le_norm (χ X - χ Y)
  suffices parts :
      ∃ (r' : x.cat → ℝ) (s' : y.cat → ℝ),
        (∀ X Y, |r' X - r' Y| ≤ ‖χ X - χ Y‖) ∧
        Quotes bank g.station r' k ∧ Quotes bank h.station s' l ∧
        5 * K * a ≤ |d.bill bank Ω r' s'| by
    obtain ⟨_,_,hr,qf,qs,pay⟩ := parts
    refine sendsSession w hK loss budget (law.session hπ) r.error hr qf qs hk hl ?_
    rw [law.value ⟨_,qf⟩ ⟨_,qs⟩ hπ,
      ← (r.accounts.account Ω).eq r.left r.right ⟨_,qf⟩ ⟨_,qs⟩]
    exact pay
  rcases four_way (gap.trans (r.detected.trans (complex_norm_le ..))) with f|f|f|f
  · exact ⟨_,_,h₁,qx.1,qy.1,f⟩
  · exact ⟨_,_,h₂,qx.2,qy.2,f⟩
  · exact ⟨_,_,h₁,qx.1,qy.2,f⟩
  · exact ⟨_,_,h₂,qx.2,qy.1,f⟩

/-- Broadcast at formats. -/
def Broadcasts (s t : Format) (K c ε δ a : ℝ) : Prop :=
  ∀ {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {x : Hall.{u} S} {y : Hall.{v} S}
    {M : Type} [GeneralizedBooleanAlgebra M] {I : Type} [Finite I]
    {bank : Bank S} {d : Deal x y M} {g : Booth x} {h : Booth y}
    {χ ψ} {u : I → Sensor x.toBase} {Ω : M} {p : Finpartition Ω} {B},
    g.shape = s → h.shape = t → Receiver bank d g h χ ψ u p K c B ε →
    ∃ q : Program h.station.box,
      len S q.bat = 1 ∧ (d.pad g h p).Sends χ a ε (δ * a) q

/-- With sufficient precision, broadcast with a positive detection gap
before normalizing onto a battery. -/
theorem broadcast [QuantAPI] (s t : Format) {K c δ : ℝ}
    (hK : 0 < K) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ a : ℝ, 0 < a ∧ Broadcasts.{u,v} s t K c ε δ a := by
  obtain ⟨V,w⟩ := QuantAPI.bound s t
  let a := c / (4 * (5 * K))
  have ha : 0 < a := by unfold a; positivity
  let z := min (δ * a) (a / (8 * K))
  have hz : 0 < z := by unfold z; positivity
  have hv : 0 < V + 1 := add_pos_of_nonneg_of_pos w.1 zero_lt_one
  let ε := z / (V+1)
  have he : 0 < ε := by unfold ε; positivity
  have loss : V * ε ≤ z :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans
      ((le_div_iff₀' hv).mp le_rfl)
  refine ⟨ε,he,a,ha,?_⟩
  intro S _ _ _ _ x y M _ I _ bank d g h χ ψ u Ω p B e₁ e₂ r
  refine sends r ((e₁.symm ▸ e₂.symm ▸ w)) hK ?_
    (loss.trans (min_le_left ..))
    ((le_div_iff₀' (by positivity)).mp (loss.trans (min_le_right ..)))
  rw [← mul_assoc]
  exact (le_div_iff₀' (by positivity)).mp le_rfl

end Deal
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
