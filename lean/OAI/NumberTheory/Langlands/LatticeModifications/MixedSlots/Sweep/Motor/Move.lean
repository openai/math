module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Motor

/-!
# Moving across a synchronized ensemble

Product move supplies a zig and an estimate on the pricing change (`price`).
`travel` uses the joint potential controlling corrected costs at every
synchronized seat during the zig (travel synchronized).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Gale

variable {a : Trial w} {i : a.I} {L : Lineup a i}
  {c : Tune w} {rain : a.Pose i → ℝ}

namespace Motor

variable (g : Motor L c rain)

abbrev Seats (L : Lineup a i) (n : ℕ) := ∀ b, Orchestra p (L.jobs b) n

abbrev Periods (L : Lineup a i) := ∀ b, Parts (L.jobs b)

abbrev decks (n : ℕ) (P : Periods L) : L.Decks :=
  fun b => (g.engine b).deck n (P b)

abbrev part (x : a.Pose i) : Periods L :=
  fun b => (g.engine b).part (x b)

abbrev fromPose (n : ℕ) (x : a.Pose i) := g.decks n (g.part x)

variable {n : ℕ}

/-- Joint sweep potential at seats of fixed periods. -/
def value (P : Periods L) : Seats L n → ℝ :=
  (g.pot.certified (g.decks n P)).choose

lemma cert (n P) : L.Cert (g.decks n P) c.H c.C c.δ rain (g.value P) :=
  (g.pot.certified _).choose_spec

def Fits (x : a.Pose i) (s : Seats L n) :=
  ∀ b, (g.engine b).Fits (x b) (s b)

def bound (_ : Motor L c rain) := c.H + c.δ * c.H + ∑ b, c.C b * c.H * Engine.aperture (L.jobs b)

variable {g} {x : a.Pose i} {s u : Seats L n}

namespace Fits
variable (h : g.Fits x s)
include h

lemma fits : L.Fits (g.fromPose n x) c.H c.C s x := fun b => (h b).deckFits

lemma good : L.Good (g.fromPose n x) c.H c.C s := ⟨x, h.fits⟩

lemma bound : |g.value (g.part x) s| ≤ g.bound := by
  have hm : |L.corr (g.fromPose n x) s| ≤
      ∑ b, c.C b * c.H * Engine.aperture (L.jobs b) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [Engine.aperture, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ =>
      (h.fits b j).abs_correction_le)
  have a := (g.cert ..).hit h.fits
  obtain ⟨l, h⟩ := g.pot.range x
  rw [abs_le, Motor.bound]
  constructor <;> linarith only [abs_le.mp hm, abs_le.mp a, l, h]

end Fits

/-- A move in each block (budget r), with voltage charged on each tour,
and price control from votes to target weights. -/
structure Move (g : Motor L c rain) (x : a.Pose i) (r : ℝ) (ξ : Volt w)
    (s u : Seats L n) : Prop where
  block (b) : (g.engine b).Move (x b) r (ξ b) (s b) (u b)
  fare (b) :
    |cost (L.tour b).votes (ξ b) - cost (weight a b) (ξ b)| ≤ c.δ * r

namespace Move
variable {r : ℝ} {ξ : Volt w} (h : g.Move x r ξ s u)
include h

lemma src : g.Fits x s := fun b => (h.block b).src
lemma dst : g.Fits x u := fun b => (h.block b).dst

lemma zig : Zig (g.Fits x) (L.Tiny (g.fromPose n x) c.H (c.tick r))
    (L.Affine (g.fromPose n x)) (c.tick r) s u :=
  Zig.prod fun b => (h.block b).zig

/-- Residual travel error after accounting for the seat corrections; from the zig
certificate tested on the joint potential. -/
lemma travel (hr : r ∈ Set.Icc 0 c.P) :
    |g.value (g.part x) s + L.corr (g.fromPose n x) s -
      (g.value (g.part x) u + L.corr (g.fromPose n x) u)| ≤ 5 * c.δ * r := by
  obtain ⟨b⟩ := w.nonempty
  have ht : c.tick r ∈ Set.Icc 0 1 := (c.ok b).t_mem hr
  have v := g.cert n (g.part x)
  refine (h.zig.estimate
    (fun z => g.value (g.part x) z + L.corr (g.fromPose n x) z)
    (c.δ * c.H * c.tick r)
    (fun _ _ h k => v.tiny h.good k.good ht)
    (fun _ h k => v.affine k (fun s hs => (h s hs).fits) ht)).trans ?_
  rw [mul_assoc c.δ, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((c.ok b).mul_t_le hr) c.delta.le) (by norm_num)

/-- Charge approximates correction difference. -/
lemma wage :
    |L.corr (g.fromPose n x) u - L.corr (g.fromPose n x) s - charge a ξ| ≤
      (∑ b, (Engine.aperture (L.jobs b) + 1) * c.δ) * r := by
  rw [Finset.sum_mul]
  simp only [Lineup.corr, charge, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun b _ => ?_)
  have m :
      |(g.fromPose n x b).correction (u b) - (g.fromPose n x b).correction (s b) -
        cost (L.tour b).votes (ξ b)| ≤ Engine.aperture (L.jobs b) * (c.δ * r) :=
    (h.block b).fare
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp m, abs_le.mp (h.fare b)]

lemma price (hr : r ∈ Set.Icc 0 c.P) :
    |g.value (g.part x) s - charge a ξ - g.value (g.part x) u| ≤ c.error L * r := by
  rw [Tune.error, add_mul, abs_le]
  constructor <;> linarith only [abs_le.mp (h.travel hr), abs_le.mp h.wage]

end Move
end Motor
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep
