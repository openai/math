module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Booth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Backs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationMore

/-! # Sharp bounds on renewed boxes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Cert

variable {k : Kit l m} {X : m.H.Bundle} (q : Cert k X)
variable {A B : Box L} {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

lemma vanishes (A : Box L) (hp : p ∈ t.uses) (h : u ≤ w) :
    (P.place p).VanishesTo (q.rad p u w A.profile) (A.lowerDepth p (w-u)) :=
  ((k.tape.lower A hp h).left q.C).square (q.booth_rad A hp h)

variable [HaveTapeDepth]

lemma backs (A : Box L) (hp : p ∈ t.uses) (h : u ≤ w) :
    (P.place p).Backs (q.rad p u w A.profile) (A.upperDepth p (w-u)) := by
  have hd := A.upperDepth_nonneg p (sub_nonneg.mpr h)
  have hs : (P.place p).Backs (t.radS p A u w) (A.upperDepth p (w-u)) :=
    ((P.place p).capturesLoss_iff_range (k.tape.sharp A hp h).generic hd).mp
      (k.tape.depth.capture hp A h)
  have ht : (P.place p).Backs (l.slots.rad p u w A.profile) (A.upperDepth p (w-u)) :=
    hs.desc (k.slots.boxMap_iso A w).epic
      (k.slots.boxMap_rad A hp (k.box u A) le_rfl h).symm
  exact (ht.left q.C).square (q.square_rad (k.box u A) hp h) (q.rad_hi _ hp h)

include q

lemma improves (A : Box L) (hp : p ∈ t.uses) (h : u ≤ w) (x) :
    (showpiece l X A w).dNeg x ≤ (showpiece l X A u).dNeg x :=
  Bundle.dNeg_eta_epic _ _ _ ((q.backs A hp h).generic (A.upperDepth_nonneg p
    (sub_nonneg.mpr h))) _

lemma reverse (A : Box L) (hp : p ∈ t.uses) (h : u ≤ w) (x) :
    (showpiece l X A u).dNeg (x - A.upperDepth p (w-u)) ≤ (showpiece l X A w).dNeg x := by
  have hd := A.upperDepth_nonneg p (sub_nonneg.mpr h)
  let d := A.upperDepth p (w-u)
  let v := P.place p
  have i := q.rad_monic (k.box u A) hp h
  have hL : v.Backs (v.lower (-d) (showpiece l X A w).obj) d := le_rfl
  obtain ⟨f,hf⟩ := i.exists_lift _ (q.backs A hp h)
  have e : (R.η.map f).Epic := by
    intro y
    obtain ⟨z,hz⟩ := hL.generic hd ((R.η.map (q.rad p u w A.profile)) y)
    refine ⟨z,R.exact.map_monic i ?_⟩
    rw [← Mor.seq_apply, ← R.η.map_seq, hf]
    exact hz
  have j := ((showpiece l X A w).shift v (-d)).dNeg_eta_epic (showpiece l X A u) f e (x-d)
  rwa [Bundle.dNeg_shift, k.tape.places.weight hp, one_mul, sub_neg_eq_add, sub_add_cancel] at j

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
