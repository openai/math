module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Play
import OAI.NumberTheory.Langlands.AF

/-! # Tape-kernel ranks under strict corresponding arrows -/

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

variable {k : Kit l m}
variable {X Y : m.H.Bundle}
variable (q : Cert k X) (r : Cert k Y)

open bip

lemma paper_left {w} (hw : 0 ≤ w) :
    q.paperMap (q.pair r) inl w ≫ₐ q.paperPair r w = inl := by
  let F := R.nObj.seq (tRight (t.T w).obj)
  have h := (q.square_inl r).paper hw
  apply bip.ext_in
  · rw [Mor.seq_assoc,paperPair,lift_fst,inl_fst]
    apply (h.seq ((q.square_fst r).paper hw)).uniq (Sq.square_aid _)
    change F.map inl ≫ₐ F.map fst = _
    rw [← AF.map_seq,inl_fst,AF.map_aid]
    rfl
  · rw [Mor.seq_assoc,paperPair,lift_snd,inl_snd]
    apply (h.seq ((q.square_snd r).paper hw)).uniq (Sq.square_zero _ _)
    change F.map inl ≫ₐ F.map snd = _
    rw [← AF.map_seq,inl_snd,AF.map_zero]

end Cert

open Filter Topology
variable {I : Type} {U : UFrame I} {T : Arith} {a : Passage U (fun _ => R) T}
namespace Depot
open Filter Topology
variable {k : Kit l m} {d : Depot a k} {X Y Z V : d.Coach}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

open bip

lemma On.paper_left (x : On X w) (y : On Y w) :
    x.bridge.mor (x.pair y).bridge
      (fun i => (X.q i).paperMap ((X.pair Y).q i) inl _) = inl := by
  rw [← Mor.seq_aid (Bridge.mor ..), ← x.pair_bridge y, ← Bridge.mor_seq,
    ← x.bridge.mor_inl y.bridge]
  exact Bridge.mor_congr _ _ ((d.wide w).mono fun i hi => (X.q i).paper_left (Y.q i) hi)

variable [RelAPI]

namespace Lift

variable {h : Lift X Y} {x : On X w} {y : On Y w}

lemma Plays.kernel_cut {g} (hg : h.Plays x y g) (lit : y.Lit) :
    x.bridge.Cut (X.window w (fun i => (h.rel i).ker)) (x.tape.map y.tape g).ker := by
  have p := x.bridge.GenMor_mor (x.pair y).bridge
    (fun i => (X.q i).paperMap ((X.pair Y).q i) inl _)
  rw [x.paper_left] at p
  have eq : x.tape.map (x.pair y).tape inl = (inl : Mor _ (bip _ _)) := x.tape.map_inl y.tape
  rw [eq] at p
  have k := p.pull (hg.cut lit)
  change x.bridge.Cut _ (Mor.asRel _).ker
  rw [RelA.ker_eq]
  refine k.congr ((d.wide w).mono fun i hi => ?_)
  rw [Coach.window,Coach.window]
  erw [((X.q i).square_inl (Y.q i)).view_pull hi, Bundle.map_inl,
    RelA.ker_eq]

lemma Plays.kernel {g} (hg : h.Plays x y g) (lit : y.Lit)
    (strict : IsBundle h.core.range.quot) :
    rk (x.tape.map y.tape g).ker = T.capacity w h.core.ker.obj := by
  have q := (h.lifts.range_ker strict).2
  simp_rw [Post.rel, ← fun i => (d.ground i).exactG.sub_rel_ker (h.rel i)] at q
  rw [← (X.core.isSat_ker Y.core h.core).sat_eq]
  exact tendsto_nhds_unique (hg.kernel_cut lit).tendsto_rk (capacity q w)

end Lift
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
