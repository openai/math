/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Compass.Boost
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Post

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

lemma spring_chip (s : Stamp) (q : ℕ)
    (e : (s.notch n q).m n = min (s.m n) (max q 1)) (c : A.Chip) :
    (c.room (s.notch n q)).ghost = (c.room s).spring q := by
  rw [Cabin.ghost,Cabin.code,Cabin.spring]
  have j : (c.room (s.notch n q)).j = (c.room s).j := rfl
  rw [j]
  by_cases l : c.Lit s
  · rw [Chip.room_on (s := s.notch n q) l,e,Chip.room_on l]
  · rw [Chip.room_off (s := s.notch n q) l,Chip.room_off l,Nat.zero_min]

def trim {I J : Type} [Fintype I] (s : Stamp) (f : J → Gal(k₀.K/ℚ) → k₀.K)
    (l : I → J) (k : I → ℤ) : A.Rod I I :=
  fun c => (c.room s).trimNib f l k

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {J : NSA.Obj.{0}}
variable (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ)

@[internal] def trim (s : Slot) (p : HPrime)
    (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) : z.Pen p :=
  ★[A := z.atlas p,t := z.finite](letI := @Fintype.ofFinite _ t; A.trim s f l k)

@[internal] def antiskew (k : z.L ⟶ᵢ fixed ℤ) : z.L ⟶ᵢ fixed ℤ := ★(-k)

lemma trim_cancel (s p) : z.trim s p f l k * z.trim s p f l (z.antiskew k) = 1 := by
  astd; funext; exact Cabin.trim_cancel ..

lemma trim_preserves (s p t a) :
    (z.trim s p f l k).Sends (z.berth t a) (z.berth t a) := by
  rw [← Rod.pull_iff]
  astd; intro c; exact Cabin.trim_preserves ..

variable {f} (u : ∀ j, z.k.TensorUnit p (f j))
include u

omit [PrismAPI] in
lemma whirl_ok : z.OkLocal (z.atPrime p (z.spin f l k)) := by
  standardize with u
  intro v σ i j; exact Cabin.whirl_ok l k u σ i j v

lemma boost_ghost {A B h} (uh : z.HasOrder A B l k h) (s) {r}
    (w : z.Note s r (z.atPrime p (z.spin f l k))) (q) :
    (z.nib (z.fromInt A) * (z.trim s p f l k * (r * z.nib (z.fromInt B)))).Sends
      (z.ghost (z.notch s q)) (z.ghost (z.notch s (q + h))) := by
  rw [← Rod.pull_iff]
  have m := z.notch_m s
  astd with u uh w m
  intro c
  change lanes _ (c.room _).ghost ≤ (lanes _ (c.room _).ghost).comap _
  rw [Atlas.spring_chip _ _ _ (m _),Atlas.spring_chip _ _ _ (m _)]
  exact Cabin.boost_ghost _ uh u q (w c)

end Params
end OAI.NumberTheory.RankCircuits.Square
