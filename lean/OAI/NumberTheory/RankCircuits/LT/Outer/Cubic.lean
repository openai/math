module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Stages
public import OAI.NumberTheory.RankCircuits.LT.Whit.Lyric

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

variable {o : Oct} {p : Primes} {t : Flight K L}

/-- After cubic descent, the condition on the tone above any rational
prime is the same at all spots. -/
lemma cubic_guest (k : Land K inside) (l : Land L o.quats)
    (cubic : t.d = 3) (good : Good L p) (v : Spot K (some p)) (x : ℂ) :
    adams (t.stretch v) x 1 = o.tr (fr p ^ (v.deg * t.stretch v)) ↔
      o.Guest (fr p) x := by
  have gk := good.under t.i
  rw [Flight.stretch,l.split good]
  by_cases h : fr p ∈ inside
  · rw [(k.degree_one gk v).mpr h,pow_one,one_mul]
    split
    · next q =>
        rw [adams_one,pow_one]
        exact ⟨fun e => ⟨fun _ => e,fun _ n => (n q).elim,fun n => (n h).elim⟩,
          fun guest => guest.raw q⟩
    · next n =>
        rw [cubic, show adams 3 x 1 = x^3-3*x by rw [adams_add_two,adams_one,adams_two]; ring]
        exact ⟨fun e => ⟨fun q => (n q).elim,fun _ _ => e,fun m => (m h).elim⟩,
          fun guest => guest.cube h n⟩
  · rw [k.degree_out gk v h,ite_eq_left (o.square_out h),adams_one,mul_one]
    exact ⟨fun e => ⟨fun q => (h (o.quats_inside q)).elim,fun a => (h a).elim,
      fun _ => e⟩, fun guest => guest.out h⟩

variable {S : Set Primes} {a : Tones L}

lemma guest_system (k : Land K inside) (l : Land L o.quats)
    (cubic : t.d = 3) (ta : Tune S a) (high : High o S a) (b : Tones K) :
    t.Down S a 1 b ↔ Occurs S 1 b ∧ Mid o S b := by
  constructor
  · intro d
    refine ⟨d.occurs, fun p hp v => ?_⟩
    obtain ⟨w,rfl⟩ := Spot.under_surjective t.i v
    rw [← cubic_guest k l cubic (ta.good p hp), ← t.deg rfl, ← high p hp]
    exact (d.tone p hp w).symm
  · rintro ⟨occ,mid⟩
    refine ⟨occ, fun _ => rfl, fun p hp w => ?_⟩
    rw [high p hp,t.deg rfl]
    exact ((cubic_guest k l cubic (ta.good p hp) _ _).mpr (mid p hp _)).symm

lemma flat (k : Land K inside) (sub : inside ≤ o.quats)
    {b : Tones K} (tb : Tune S b) (high : High o S b) : Mid o S b := by
  intro p hp v
  rw [high p hp v]
  constructor
  · intro q; rw [(k.degree_one (tb.good p hp) v).mpr (o.quats_inside q),pow_one]
  · exact fun h n => (n (sub h)).elim
  · intro h; rw [k.degree_out (tb.good p hp) v h]

theorem Peak.plateau [CFT.Global] [Descent] [Lyric] (pk : Peak) : Plateau := by
  intro o K _ _ k
  by_cases sub : inside ≤ o.quats
  · have l : Land K o.quats := by rwa [o.quats_inside.antisymm sub]
    obtain ⟨_,_,tb,high⟩ := pk o K l
    exact ⟨_,_,tb,flat k sub tb high⟩
  obtain ⟨L,f,n,l⟩ := land o.quats o.quats_open
  obtain ⟨t,cubic,guide⟩ := k.cubic l sub
  obtain ⟨S,a,ta,high⟩ := pk o L l
  obtain ⟨b,d,unique⟩ := Descent.cubic (ta.summit guide) cubic
  have iff := guest_system k l cubic ta high
  have mid := ((iff b).mp d).2
  refine ⟨S,b,ta.down d (allComplex (k (Classical.arbitrary _)).le) ?_,mid⟩
  intro p hp v σ
  have occ := Lyric.conjugate d.occurs σ
  exact unique _ ((iff _).mpr ⟨occ,fun q hq _ => mid q hq _⟩) p hp v

end OAI.NumberTheory.RankCircuits.LT.Outer
