module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Coach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Pair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Socket

/-! # Coupling coaches -/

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

namespace Coach

variable (X Y)

@[instance_reducible] def pair : d.Coach where
  body i := (X.body i).bip (Y.body i)
  core := X.core.bip Y.core
  base := Bridge.socketPair d.ground X.base Y.base
  slot w f := (X.slot w f).bip (Y.slot w f)
  pay w _ hf := Bridge.socketPair (d.mail w _) (X.pay w hf) (Y.pay w hf)
  q i := (X.q i).pair (Y.q i)
  err w := by simpa only [Cert.pair_err,zero_add] using (X.err w).add (Y.err w)

open bip


variable {X Y}

structure Track (X Y : d.Coach) where
  b (i) : Mor (X.body i).obj (Y.body i).obj
  wire (i) : Mor (X.q i).wire (Y.q i).wire
  square (i) : (X.q i).Square (Y.q i) (wire i) (b i)

namespace Track

variable (r : Track X Y)

def mail (w) (hf : l.SlotOK 0 f) :=
  (X.pay w hf).mor (Y.pay w hf) (fun i => (d.mail w f i).c.map (r.b i))

lemma res (w) (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) (le : g ≤ f) :
    X.res w hf hg ≫ₐ r.mail w hg = r.mail w hf ≫ₐ Y.res w hf hg := by
  unfold Coach.res mail
  rw [← Bridge.mor_seq, ← Bridge.mor_seq]
  exact Bridge.mor_congr _ _ (.of_forall fun i =>
    (r.square i).res (hf.all_width _) (hg.all_width _) le)

lemma rad (hp : p ∈ t.uses) (le : u ≤ w) (hf : l.SlotOK 0 f) :
    X.rad p u w hf ≫ₐ r.mail w hf = r.mail u hf ≫ₐ Y.rad p u w hf := by
  unfold Coach.rad mail
  rw [← Bridge.mor_seq, ← Bridge.mor_seq]
  exact Bridge.mor_congr _ _ (.of_forall fun i =>
    (r.square i).rad (hf.all_width _) hp (by gcongr))

end Track

variable (X Y)

def left : Track (X.pair Y) X :=
  ⟨fun _ => fst, fun _ => fst, fun i => (X.q i).square_fst (Y.q i)⟩

lemma left_mail (w) (hf : l.SlotOK 0 f) : (X.left Y).mail w hf = fst :=
  Bridge.socketPair_fst _ (X.pay w hf) (Y.pay w hf)

def right : Track (X.pair Y) Y :=
  ⟨fun _ => snd, fun _ => snd, fun i => (X.q i).square_snd (Y.q i)⟩

lemma right_mail (w) (hf : l.SlotOK 0 f) : (X.right Y).mail w hf = snd :=
  Bridge.socketPair_snd _ (X.pay w hf) (Y.pay w hf)

lemma pair_res (w) (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) (le : g ≤ f) :
    (X.pair Y).res w hf hg = bip.map (X.res w hf hg) (Y.res w hf hg) := by
  refine bip.ext_in ?_ ?_
  · simpa [left_mail] using (X.left Y).res w hf hg le
  · simpa [right_mail] using (X.right Y).res w hf hg le

lemma pair_rad (hp : p ∈ t.uses) (le : u ≤ w) (hf : l.SlotOK 0 f) :
    (X.pair Y).rad p u w hf = bip.map (X.rad p u w hf) (Y.rad p u w hf) := by
  refine bip.ext_in ?_ ?_
  · simpa [left_mail] using (X.left Y).rad hp le hf
  · simpa [right_mail] using (X.right Y).rad hp le hf

end Coach

namespace On

variable (x : On X w) (y : On Y w)

@[instance_reducible] def pair : On (X.pair Y) w where
  tape := x.tape.bip y.tape
  bridge := (x.bridge.bip y.bridge).socket (fun i => (X.q i).paperPair (Y.q i) _)
    ((d.wide w).mono fun i hi => (X.q i).paperPair_iso (Y.q i) hi)

lemma pair_bridge :
    (x.pair y).bridge.mor (x.bridge.bip y.bridge)
      (fun i => (X.q i).paperPair (Y.q i) _) = aid _ :=
  (x.bridge.bip y.bridge).socket_mor _ _

lemma pair_ev (hf : l.SlotOK 0 f) :
    (x.pair y).ev hf = bip.map (x.ev hf) (y.ev hf) := by
  have id : ((X.pair Y).pay w hf).mor ((X.pay w hf).bip (Y.pay w hf))
      (fun i => ((d.mail w f i).c.bipIso _ _).hom) = aid _ :=
    Bridge.socketPair_mor _ (X.pay w hf) (Y.pay w hf)
  rw [← Mor.seq_aid ((x.pair y).ev hf), ← id, ← Mor.aid_seq (bip.map ..)]
  erw [← pair_bridge x y]
  unfold ev
  rw [← Bridge.mor_bip_map, ← Bridge.mor_seq, ← Bridge.mor_seq]
  exact Bridge.mor_congr _ _ ((d.wide w).mono fun i hi =>
    ((X.q i).ev_pair (Y.q i) hi (hf.all_width _)).symm)

end On
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
