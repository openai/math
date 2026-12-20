module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Frame
public import OAI.NumberTheory.ShaAV.Seed.Ram.Continuation
public import OAI.NumberTheory.ShaAV.Metric.API
import OAI.NumberTheory.ShaAV.Seed.Trap.Continue
import OAI.NumberTheory.ShaAV.Metric.Group

/-!
# Transfer under multiplication maps of arbitrary size

An approximate continuation on the valuation ring induces an approximate
homomorphism on points of X:

* Use `continue_graph` to see that, applying φ to the frames of x,y,x+y,
  we are close to those of some x',y',x'+y'.
* The relation "φ(frame x) is close to frame x'" thus gives a well-defined
  homomorphism (on points over our field) to points modulo the subgroup of
  points of small invariant distance to 0 (with suitably increased threshold).
* Hence φ(frame (m•x+b)) is close to frame (m•x'+b) for any m, b over the base.
-/

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

section Add

variable (X : AV) (w : World) (K L : Amb) (φ : ℂ → ℂ)

/-- Approximate continuation compatible with multiplication and translation. -/
@[expose] public def Carries (δ : ℝ) : Prop :=
  ∀ x, X.Rat L x → ∃ y : X,
    w.sup (φ ∘ frame X w x - frame X w y) < δ ∧
    ∀ (m : ℕ) (b : X), X.Rat K b →
      w.sup (φ ∘ frame X w (m • x + b) - frame X w (m • y + b)) < δ

variable {K L} {r δ : ℝ}

private def Close (r : ℝ) (x y : X) : Prop :=
  w.sup (φ ∘ frame X w x - frame X w y) < r

private theorem carries [Mist.Ultra w.v] [MetricKit] [X.Standard] [X.Algebraic]
    (d : X.Defined K) (hL : K ≤ L) (fix : ∀ z ∈ K, φ z = z)
    (hr : 0 < r) (hδ : X.slack w * r ≤ δ)
    (add : ∀ x y, X.Rat L x → X.Rat L y → ∃ a b,
      Close X w φ r x a ∧ Close X w φ r y b ∧ Close X w φ r (x+y) (a+b)) :
    Carries X w K L φ δ := by
  let R := Close X w φ r
  have uniq {x a b} (ha : R x a) (hb : R x b) : X.gap w a b < δ := by
    have : X.chord w a b < r := by
      rw [← frame_dist]
      exact tri w (by rw [w.sup_sub_comm]; exact ha) hb
    mist only [this, hδ]
  have total {x} (hx : X.Rat L x) : ∃ y, R x y := by
    obtain ⟨a, _, ha, -⟩ := add x x hx hx
    exact ⟨a, ha⟩
  have le : r ≤ δ := by mist only [hr, hδ]
  intro x hx
  obtain ⟨y, hy⟩ := total hx
  refine ⟨y, lt_of_lt_of_le hy le, fun m b hb => ?_⟩
  have rat k : X.Rat L ((k : ℕ) • x + b) :=
    (d.mono hL).rat_add ((d.mono hL).rat_nsmul _ hx) (hb.mono hL)
  suffices step : ∀ c, R (m • x + b) c → X.gap w c (m • y + b) < δ by
    obtain ⟨c, hc⟩ := total (rat m)
    exact tri w (lt_of_lt_of_le hc le) (by
      rw [frame_dist]
      exact (X.chord_le_gap ..).trans_lt (step c hc))
  induction m with
  | zero =>
    rw [zero_smul, zero_smul, zero_add]
    intro c hc
    refine uniq hc ?_
    have fixed : φ ∘ frame X w b = frame X w b :=
      funext fun i => fix _ (frame_mem X w b hb i)
    simpa [R, Close, fixed] using hr
  | succ m ih =>
    rw [succ_nsmul', succ_nsmul', add_assoc, add_assoc]
    obtain ⟨a, z, ha, hz, haz⟩ := add _ _ hx (rat m)
    intro c hc
    exact (X.gap_triangle ..).trans_lt (max_lt (uniq hc haz)
      ((X.gap_add ..).trans_lt (max_lt (uniq ha hy) (ih z hz))))

end Add

/-- For a fixed AV over F, and any prescribed precision δ,
there is a precision ε of approximate continuation sufficient to induce
`Carries` to precision δ, uniformly over all finite places and extensions. -/
public theorem transfer [MetricKit] (X : AV) [X.Standard] [X.Algebraic]
    {F : Amb} [NumberField F] (d : X.Defined F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      ∀ (p : Nat.Primes) (e : Pad p) (K L : Amb), F ≤ K → K ≤ L →
        ∀ φ, Continuation K L e ε φ →
          Carries X (.fin e) (K ⊔ ur e) (L ⊔ ur e) φ δ := by
  let r := min (δ / X.slack.bound) 1
  have hr : 0 < r := lt_min (div_pos hδ X.slack.bound_pos) one_pos
  have hr' : r ≤ 1 := min_le_right ..
  obtain ⟨η, hη, approx⟩ := continue_graph X d r hr hr'
  refine ⟨min η δ, lt_min hη hδ, min_le_right .., fun p e K L hK hL φ cont => ?_⟩
  let w := World.fin e
  have hF : F ≤ K ⊔ ur e := hK.trans le_sup_left
  have le : K ⊔ ur e ≤ L ⊔ ur e := sup_le_sup_right hL _
  have small : X.slack w * r ≤ δ := by
    unfold r
    mist only [hδ, X.slack.le_bound w]
  refine carries X w φ (d.mono hF) le (fun _ => cont.fixes) hr small ?_
  intro x y hx hy
  let z : Fin 3 → X := ![x, y, x+y]
  let u i := frame X w (z i)
  let v i := φ ∘ u i
  have hz i : X.Rat (L ⊔ ur e) (z i) := by
    fin_cases i
    · exact hx
    · exact hy
    · exact (d.mono (hF.trans le)).rat_add hx hy
  have rel : Respects F w η (Function.uncurry u) (Function.uncurry v) := by
    intro P hm hb he
    have hh := cont.eval_le (z := Function.uncurry u) (fun d => hF (hm d)) hb
      (fun i => frame_mem X w _ (hz i.1) i.2)
      (fun i => frame_le X w _ i.2)
    rw [he, map_zero, norm_zero] at hh
    exact hh.trans (max_le hη.le (min_le_left ..))
  have hu i : w.sup (u i) = 1 := frame_sup ..
  have hv i : w.sup (v i) = 1 := by
    rw [← hu i]
    exact w.sup_congr fun _ => cont.norm _
  obtain ⟨t, ht, -, a, b, ha, hb, hab⟩ := approx w u v rel hu hv
    ⟨x, y, frame_rep .., frame_rep .., frame_rep ..⟩
  have good i {c} (hc : Represents X c (t i)) : Close X w φ r (z i) c :=
    frame_transfer X w _ hr' cont.one
      (w.sup_lt one_pos fun j => cont.residue (frame_le X w _ j)) hc (ht i)
  exact ⟨a, b, good 0 ha, good 1 hb, good 2 hab⟩

end SAV.Trap
