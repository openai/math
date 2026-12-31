module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Hull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Row
import OAI.NumberTheory.Langlands.FundamentalCurve.AmbientConstruction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic

/-! # Exactness on coach tapes -/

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

open Filter Topology
variable {I : Type} {U : UFrame I} {T : Arith} {a : Passage U (fun _ => R) T}
namespace Depot
open Filter Topology
variable {k : Kit l m} {d : Depot a k} {X Y Z V : d.Coach}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}
variable [RelAPI]

namespace Lift

lemma slot_eq_zero {h : Lift X Y} (hz : h.core = 0) (w) (hf : l.SlotOK 0 f) :
    h.slot w f = 0 := by
  have e : (h.add h).core = h.core := by
    change h.core + h.core = h.core
    rw [hz,add_zero]
  have g := (h.add h).same h e w hf
  rwa [slot_add _ _ _ hf, add_eq_left] at g

variable {h : Lift X Y} {g : Lift Y Z} {x : On X w} {y : On Y w} {z : On Z w}

lemma Plays.eq_zero {p} (hp : h.Plays x y p) (lit : y.Lit) (hz : h.core = 0) : p = 0 := by
  obtain ⟨f,hf,mono⟩ := lit
  rw [← mono.cancel, ← hp.eq hf, slot_eq_zero hz _ hf, Mor.zero_seq, Mor.seq_zero]

omit [RelAPI] in
private lemma epi {A B : T.Bundle} (ha : A.Neutral) (hb : B.Neutral)
    {p : Mor A.obj B.obj} (e : (A.map B p).Epic) :
    p.Epic := by
  have := (ha.obj.coker hb.obj p).isBundle
  let C := Bundle.of p.range.quot
  have pr : p.range.proj = 0 := by
    apply B.map_injective C
    rw [← e.cancel, Bundle.map_zero, Mor.seq_zero, ← Bundle.map_seq,
      p.exact_range.seq_eq_zero, Bundle.map_zero]
  rw [Mor.epic_iff_range, ← p.range.ker_proj, pr, Mor.ker_zero]

lemma Plays.arrive [T.Coherent] {p q} (hp : h.Plays x y p) (hq : g.Plays y z q)
    (lx : x.Lit) (lz : z.Lit) (short : ShortExactA h.core g.core)
    (rank : y.tape.rank = x.tape.rank + z.tape.rank) :
    ShortExactA p q := by
  have ker : rk (y.tape.map z.tape q).ker = x.tape.rank := by
    have strict : IsBundle g.core.range.quot := by
      rw [short.epic.range, isBundle_quot_iff]
      exact fun _ _ => le_top
    rw [hq.kernel lz strict, x.rank]
    exact T.capacity_iso _ (g.core.ker.incl_monic.iso short.monic
      (by rw [Sb.range_incl, short.exact.range]))
  refine short_of_euler (hp.monic lx short.monic)
    (Plays.eq_zero (hp.seq hq) lz short.exact.seq_eq_zero)
    (epi y.neutral z.neutral ?_) ?_ ?_
  · apply (len_faithful _).epic_of_rk
    apply add_left_cancel (a := x.tape.rank)
    calc
      _ = y.tape.rank := by rw [← ker]; exact (len _).ker_add_rk _
      _ = _ := rank
  · simpa only [Bundle.rank_eq_rk] using rank
  · change y.tape.deg = x.tape.deg + z.tape.deg
    rw [y.neutral.deg,x.neutral.deg,z.neutral.deg,zero_add]

end Lift
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
