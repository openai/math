module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Arena

/-!
# Following usable gaps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track

open Analysis.Langlands
open Logic.Langlands.Pulse Real

variable [Scope] [Clock]
variable {o : ∀ [Tick], Arena} {L : ∀ [Tick], Mill}

/-- Routes at a given gap. -/
def Road (o : ∀ [Tick], Arena) (L : ∀ [Tick], Mill)
    (P : ∀ [Tick], Nat.Primes → Prop) (g : ∀ [Tick], ℝ) : Prop :=
  ∀ {s : Side} {b c : ∀ [Tick], Band},
    (∀ [Tick], b.w = o.w) →
    (∀ [Tick], Band.gap s b c = g) →
    (Often (o.P^5 ≤ exp g) →
      Negligible fuel (glim (b.other s / c.m)) ∧
      Negligible fuel (glim (c.other s.flip / b.m))) →
    Route L s b c (fun p => Often (P p))

namespace Road

variable (o) (h : Stops.Loaded o.toStops) {a b : ∀ [Tick], ℝ}
include h

lemma jump (x : Often (|a| ≤ o.span)) (y : Often (|b| ≤ o.span))
    (j : Road o L o.near (b-a)) : Jump o L (o.low a) (o.high b) where
  base := by pulse [x] with x; exact ⟨_,x,rfl⟩
  top := by pulse [y] with y; exact Or.inl ⟨_,y,rfl⟩
  route := j (by intros; rfl) (by intros; rfl)
    (fun e => ⟨(h.across e).left,(h.across e).right⟩)

lemma pier (x : Often (|a| ≤ o.span)) (y : Often (|b| ≤ o.span))
    (u : Road o L o.near (1-a)) (v : Road o L o.near (0-a))
    (d : Road o L o.small (b - -o.z)) : Pier o L (o.low a) (o.high b) where
  behind := {
    base := by pulse [x] with x; exact ⟨_,x,rfl⟩
    top := by pulse; exact Or.inr rfl
    route := u (by intros; rfl) (by intros; rfl)
      (fun e => ⟨(h.behind e).left,(h.behind e).right⟩) }
  first := by pulse [y] with y; exact Or.inl ⟨_,y,rfl⟩
  up := v (by intros; rfl) (by intros; rfl)
    (fun e => ⟨(h.ahead e).left,(h.ahead e).right⟩)
  down := d (by intros; rfl) (by intros; rfl)
    (fun e => ⟨(h.back e).right,(h.back e).left⟩)

end Road

/-- Lower cutoff and wide-prime zone ready there. -/
structure Clear (o : ∀ [Tick], Arena) (L : ∀ [Tick], Mill)
    (Δ : ∀ [Tick], ℝ) : Prop where
  threshold : Often (L.threshold + 1 ≤ Δ)
  tall : Often (o.P^5 ≤ exp Δ)
  good : Often (∀ p : Nat.Primes, Δ - 2 ≤ log p.val → L.K.good p)

variable {Δ g : ∀ [Tick], ℝ} {P : ∀ [Tick], Nat.Primes → Prop}

lemma Clear.use (h : Clear o L Δ) (u : Often (Δ ≤ g))
    (E : ∀ [Tick], Finset Nat.Primes)
    (r : Negligible base (glim ((∑ p ∈ E, pMass p) / o.w)))
    (z : Often (∀ p, zone g p → p ∉ E → P p)) :
    Road o L P g := by
  intro s b c w e v
  obtain ⟨l,t⟩ := v (by
    pulse [h.tall,u] with a u; exact a.trans (exp_le_exp.mpr u))
  refine ⟨⟨l,t,?_,?_⟩, E, by simpa only [Rare,w], ?_⟩
  · pulse [h.threshold,u] with a u
    rw [e]; exact a.trans u
  · pulse [h.good,u] with a u
    rw [e]
    intro p hp; exact a p (by linarith only [u,(abs_le.mp hp).1])
  · intro p hp nz
    pulse [hp,nz,z] with hp nz z
    rw [e] at hp
    exact z _ hp nz

lemma Clear.safe (h : Clear o L Δ) (u : Often (Δ ≤ g))
    (z : Often (∀ p, zone g p → P p)) :
    Road o L P g := by
  apply h.use u ∅
  · convert (negligible_zero (s:=base)) using 1; pulse; simp
  · pulse [z] with z; exact fun _ g _ => z _ g

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
