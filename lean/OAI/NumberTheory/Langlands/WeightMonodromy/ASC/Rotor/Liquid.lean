module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Resonate
public import OAI.NumberTheory.Langlands.FlagOps
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Relay
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Wiring

/-! Exact-loss cells. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open GaloisReciprocity
variable {S : Static} {G : Type} {A E : Alphabet}

/-- Marker loss admits the scalar quadratic formula when all ages
are the very same marker. If one age changes amongst scalars it pays
the corresponding linear price. -/
structure Melt (w c : ℝ) (loss : (G → S.Flag A) → ℝ) : Prop where
  cap : 0 ≤ w
  rate : 0 ≤ c
  same {x} (hx : x ∈ Ages (S.Cut A) w) : loss (fun _ => x) = c * x.pair x
  amid {x y} (hx : ∀ g, x g ∈ Ages (S.Cut A) w) (hy : ∀ g, y g ∈ Ages (S.Cut A) w)
      {t} (ht : t ∈ Set.Icc 0 w) (i : G)
      (tx : ∀ j, j ≠ i → x j = .constant t) (ty : ∀ j, j ≠ i → y j = .constant t) :
    loss y - loss x = (2*c / Nat.card G) * t * ((y i).mean - (x i).mean)

/-- Add a charge to the loss. The charged loss is supermodular.
Using only one of the carrier ports kills the charge. -/
structure Liquid (w c : ℝ) (loss value : (G → S.Flag A) → ℝ)
    (read : G → Port E A) : Prop extends Melt w c loss where
  blend {x y} (hx : ∀ g, x g ∈ Ages (S.Cut A) w) (hy : ∀ g, y g ∈ Ages (S.Cut A) w) :
    value x + value y ≤ value (x ⊓ y) + value (x ⊔ y)
  plain (i : G) {x : G → S.Flag E} (hx : ∀ g : G, x g ∈ Ages (S.Cut E) w) :
    value (fun g => S.run (read i) (x g)) = loss (fun g => S.run (read i) (x g))

theorem run_age {w : ℝ} (p : Port E A) {x : S.Flag E} (hx : x ∈ Ages (S.Cut E) w) :
    S.run p x ∈ Ages (S.Cut A) w :=
  S.run_inRange p hx

namespace Liquid

def line (value : (G → S.Flag A) → ℝ) (read : G → Port E A) (x : S.Flag E) : ℝ :=
  value (fun g => S.run (read g) x)

variable {w c : ℝ} {loss value : (G → S.Flag A) → ℝ} {read : G → Port E A}
  (h : Liquid w c loss value read)

include h

private theorem isolate {x : G → S.Flag E} (hx : ∀ g, x g ∈ Ages (S.Cut E) w)
    {t : ℝ} {i : G} (tx : ∀ j, j ≠ i → x j = .constant t) :
    value (fun g => S.run (read g) (x g)) = loss (fun g => S.run (read g) (x g)) := by
  have : (fun g => S.run (read g) (x g)) = (fun g => S.run (read i) (x g)) := by
    funext g
    by_cases e : g = i
    · rw [e]
    · simp [tx g e]
  rw [this, h.plain i hx]

variable [Nonempty G]

theorem exact_common {x} (hx : x ∈ Ages (S.Cut E) w)
    (same : ∀ i j, S.run (read i) x = S.run (read j) x) :
    line value read x = c * x.pair x := by
  inhabit G
  unfold line
  simp_rw [show (fun i => S.run (read i) x) = (fun _ => S.run (read default) x) from
    funext fun i => same i default]
  rw [h.plain default (fun _ => hx), h.same (run_age _ hx), Rack.pair_run]

theorem pool : Pool (fun x => value (fun g => S.run (read g) (x g)))
    w (2*c / Nat.card G) where
  cap := h.cap
  rate := by have := h.rate; positivity
  zero := by
    change line value read 0 = 0
    rw [h.exact_common (x := 0) (const_ages ⟨le_rfl, h.cap⟩) (by simp)]
    simp
  blend hx hy := by
    simp_rw [Pi.inf_apply, Pi.sup_apply, Rack.run_inf, Rack.run_sup]
    exact h.blend (fun g => run_age _ (hx g)) (fun g => run_age _ (hy g))
  amid {x y} hx hy {_} ht i tx ty := by
    rw [h.isolate hx tx, h.isolate hy ty]
    rw [h.amid (fun g => run_age _ (hx g)) (fun g => run_age _ (hy g)) ht i]
    · rw [Rack.mean_run, Rack.mean_run]
    · intro j e; rw [tx j e, Rack.run_constant]
    · intro j e; rw [ty j e, Rack.run_constant]

theorem basin [Finite G] : Basin (line value read) w (2*c) := by
  have := h.pool.basin
  rw [div_mul_cancel₀ _ (by exact_mod_cast (Nat.card_pos (α := G)).ne')] at this
  exact this

theorem wire {D : Alphabet} (f : Port D E)
    (same : ∀ i j, f.trans (read i) = f.trans (read j)) :
    Basin.ExactWire (line value read) w (2*c) f := by
  intro x hx
  refine ⟨run_age _ hx, ?_⟩
  rw [h.exact_common (run_age f hx), mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  intro i j
  rw [← Rack.run_trans, ← Rack.run_trans, same i j]

end Liquid
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Marker saturation propagates from graph tags to resonant tags. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open GaloisReciprocity
variable {S : Static} {G : Type} {A B : Alphabet} {w c : ℝ}

/-- Saturation on an age field. -/
structure Wet (w c : ℝ) (value : (G → S.Flag A) → ℝ) (x : G → S.Flag A) : Prop where
  ages (g) : x g ∈ Ages (S.Cut A) w
  law (g g') : (x g).law = (x g').law
  paid (g) : c * (x g).pair (x g) ≤ value x

/-- Saturation for 1-Lipschitz ages. -/
def Soak (w c : ℝ) (value : (G → S.Flag A) → ℝ) (x : G → S.Flag A) : Prop :=
  ∀ m : Motion w, LipschitzWith 1 m.age → Wet w c value (fun g => m.run (x g))

theorem Soak.run {e : (G → S.Flag A) → ℝ} {f : (G → S.Flag B) → ℝ} {x : G → S.Flag A}
    (h : Soak w c e x) (p : Port A B)
    (pad : ∀ u, (∀ g, u g ∈ Ages (S.Cut A) w) → f (fun g => S.run p (u g)) = e u) :
    Soak w c f (fun g => S.run p (x g)) := by
  intro m lip
  simp_rw [Motion.run_port]
  have hu := h m lip
  refine ⟨fun g => run_age p (hu.ages g), fun g g' => ?_, fun g => ?_⟩
  · simpa only [Rack.law_run] using hu.law g g'
  · rw [Rack.pair_run, pad _ hu.ages]
    exact hu.paid g

theorem soak_iff [Nonempty G] (value : (G → S.Flag A) → ℝ) (read : G → Port B A) (x : S.Flag B) :
    Soak w c value (fun g => S.run (read g) x) ↔
      Basin.ExactOne (Liquid.line value read) w (2*c) x := by
  simp only [Soak, Motion.run_port, Basin.ExactOne, Basin.Full, Liquid.line,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  constructor
  · intro h m lip
    inhabit G
    exact ⟨m.ages x, by simpa only [Rack.pair_run] using (h m lip).paid default⟩
  · intro h m lip
    refine ⟨fun g => run_age _ (m.ages x), by simp, fun g => ?_⟩
    rw [Rack.pair_run]
    exact (h m lip).2

variable {I : Type} [Finite I] (r : Recipe G I) (i : I)

def ping (C : Climate S) (g : G) : S.Flag (r.Hot.prod (r.Phase i)) :=
  C.tag (feedPort _ _ (far r i g)) r.theta

theorem Liquid.sensor [Finite G] [Nonempty G] {C : Climate S}
    {loss value : (G → S.Flag r.stock.full) → ℝ}
    {v : (G → S.Flag (r.Hot.prod (r.Phase i))) → ℝ}
    (h : Liquid w c loss value (r.listen i)) (graph : Soak w c v (ping r i C))
    (pad : ∀ u, (∀ g, u g ∈ Ages (S.Cut _) w) →
      value (fun g => S.run (relay r i) (u g)) = v u) :
    Soak w c value ((r.palette C).y i) := by

  have lift := graph.run (relay r i) pad
  simp_rw [ping, ← Climate.tag_trans, relay_read, Recipe.read] at lift
  simp_rw [Climate.tag_trans, soak_iff] at lift
  rw [funext (r.palette_y_eq C i), soak_iff]
  exact h.basin.resonate lift (h.wire _ fun _ _ => by rw [r.noise_listen, r.noise_listen])

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
