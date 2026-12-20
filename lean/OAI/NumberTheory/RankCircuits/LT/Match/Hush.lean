module
public import OAI.NumberTheory.RankCircuits.LT.Match.Panel
public import OAI.NumberTheory.RankCircuits.LT.Amp.Ledger
public import OAI.NumberTheory.RankCircuits.LT.Amp.Pad
public import OAI.NumberTheory.RankCircuits.LT.Amp.GL

/-! Combine local level invariance. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes}

local notation "bank" => Ade.placeG K

def Hush (s : Set (Place K)) (A : Parcel K) : Prop :=
  ∀ᶠ g in 𝓝 1, point ((bank).clip s g) * A = A

namespace Hush
variable {A B : Parcel K} {s t : Set (Place K)}

lemma union (h : Hush s A) (k : Hush t A) (d : Disjoint s t) :
    Hush (s ∪ t) A := by
  filter_upwards [h,k] with x hx hy
  rw [(bank).clip_union d, point_mul, mul_assoc, hy, hx]

lemma of_project (h : Hush s B) (p : B*A=A) : Hush s A :=
  h.mono fun _ hx => by rw [← p, ← mul_assoc, hx]

lemma level (h : Hush (finPlaces K) A) : Ade.leftLevel K A := by
  filter_upwards [h] with g hg
  intro e
  rwa [(bank).clip_of_mem] at hg
  rintro ⟨_|p,v⟩ hv
  · change v.readG (Ade.getG none g) = 1
    rw [e,map_one]
  · exact (hv (fun e => by cases e)).elim

lemma bad (p : Pad S A) : Hush (badPlaces K S) A := by
  have t := ((bank).continuous_clip (badPlaces K S)).tendsto 1
  rw [map_one] at t
  exact (t.eventually p.level).mono fun _ h => h ((bank).clip_mem _ _)

lemma iw (j : Key K S) : Hush {j.loc} j.v.eI := by
  have t := j.loc.continuous_readG.tendsto 1
  rw [map_one] at t
  filter_upwards [t (j.v.iw_open.mem_nhds j.v.iw.one_mem)] with g hg
  rw [(bank).clip_singleton]
  exact j.v.point_mul_eI hg

lemma patch (h : s ⊆ finPlaces K) : Hush s ((bank).pad s) := by
  have o := (bank).open_window (s:=sᶜ) (by
    rintro ⟨_|p,v⟩ hv
    · exact (h (not_not.mp hv) rfl).elim
    · exact v.ballG_open)
  filter_upwards [o.mem_nhds ((bank).window _).one_mem] with g hg
  have m := (bank).clip_tail hg
  rw [Bank.tail, compl_compl] at m
  exact ((bank).avg_pad _).left _ m

end Hush

end OAI.NumberTheory.RankCircuits.LT.Match
