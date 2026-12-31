module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Flue.Beacon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coal.Flicker
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen

/-! CoinSized-room fee insertions in the short and absolute metrics. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac Topology
open Filter Supply ArithmeticShtukas.Sparks

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {m : I → Marker}

open ArithmeticShtukas Insert
namespace Flue

variable {A Z Y : I → Tokens} {z : Qty}

abbrev Bowls (p : Lamps M) (A : I → Tokens) :=
  ∀ i, (p i).Cut (M.V i (A i))

abbrev Logs (M : Machine I) (Y : I → Tokens) :=
  ∀ i, Coal (M.V i (Y i))

structure Stove (s : Station I) (z : Qty) (P : Plate p) : Prop
    extends Aboard s p where
  squeeze : Squeeze s z z P P
  boots {m A r} : Mark s z A m → Auth s A r →
    Booted s p m (fun i => P.signed i (A i) (r i))

/-- Any true authenticated sleeve. -/
def Brand (s : Station I) (P : Plate p) {A} (H : Bowls p A) :=
  ∃ r, Auth s A r ∧ H = fun i => P.signed i (A i) (r i)

def Red (s : Station I) (g : Logs M Y) :=
  ∀ᶠ i in s.U.f, (g i).Good (M.bench i).rank

def Live (s : Station I) (p : Lamps M) (g : Logs M Y) :=
  ∃ k : Coins M Y, (∀ᶠ i in s.U.f, Exposes (k i) (g i).ray) ∧ Vacant s p k

def OneSpark (s : Station I) (m : I → Marker) (g : Logs M Y)
    (H : Bowls p A) (K : Bowls p Z) :=
  (tariff s p m).Fits
    (fun i => ((p i).eval.map
      (Insert.one ((M.book i).mul (A i) (Y i) (Z i)) (g i).ray)).push
        ((p i).wr (H i) (g i).source))
    (fun i => (p i).wr (K i) (g i).target)

variable {P : Plate p} {g : Logs M Y}
variable {H H' : Bowls p A}

lemma Red.left (r : Red s g) :
    CoinSized s (fun i => (g i).source) := r.mono fun _ e => e.one.1

lemma Red.right (r : Red s g) :
    CoinSized s (fun i => (g i).target) := r.mono fun _ e => e.one.2

namespace Stove
variable [OpenWater] (t : Stove s z P)
include t

omit [OpenWater] in
lemma true_boot (a : Beacon s z m A) (h : Brand s P H) : Booted s p m H :=
  let ⟨_,r,e⟩ := h
  e ▸ t.boots a.toMark r

lemma lit (a : Beacon s z m A) (h : Brand s P H) (h' : Brand s P H') :
    (tariff s p m).Fits H H' := by
  have r : CoinSized s (M := M) (fun i => tUnit (M.N i)) :=
    .of_forall fun _ => Bench.rank_unit _
  apply (boots_iff t.full r _ _).mp
  apply Ble.inflate _ ((t.true_boot a h').wr t.full r)
  obtain ⟨_,x,rfl⟩ := h
  obtain ⟨_,y,rfl⟩ := h'
  have z := (t.sail.tight t.squeeze).arm t.full a.toMark a.spare r.fits r.fits
    (fun _ => aid _) x y
  simpa only [Active.wl_aid,Bench.Eye.map_aid,Mor.aid_push] using! z

lemma same (a : Beacon s z m A) (h : Brand s P H) (h' : Brand s P H') :
    (tariff s p m).Close H H' :=
  ⟨t.lit a h h',t.lit a h' h⟩

variable {K K' : Bowls p (fun i => A i ∪ Y i)}

lemma sparks (l : Rung s m A Y) (red : Red s g)
    (a : Beacon s z m A) (h : Brand s P H) (k : Brand s P K) :
    OneSpark s m g H K := by
  have b := l.next t.toAdjusted a
  apply Ble.inflate _ ((t.true_boot b k).wr t.full red.right)
  obtain ⟨_,x,rfl⟩ := h
  obtain ⟨_,y,rfl⟩ := k
  have z := (t.sail.tight t.squeeze).payload t.full a.toMark b.toMark a.spare b.spare
    (l.fits.disj.mono fun _ e => (deg_union e).symm)
    red.left.fits red.right.fits (fun i => (M.bench i).F.map (g i).ray) x y
  simp only [Payload.act,Active.wl_passive,← AF.map_seq] at z
  exact z

/-- If competing cuts are of equal size and also respect this one passive
insertion, agreement at the start is equivalent to agreement at the end. -/
lemma carry (l : Rung s m A Y) (red : Red s g) (live : Live s p g)
    (a : Beacon s z m A) (h : Brand s P H) (k : Brand s P K)
    (f : OneSpark s m g H' K') (r : Booted s p m K')
    (rh : (tariff s p m).Match (fun i => rk (H i)) (fun i => rk (H' i)))
    (rk : (tariff s p m).Match (fun i => rk (K i)) (fun i => rk (K' i))) :
    (tariff s p m).Close H H' ↔ (tariff s p m).Close K K' := by
  obtain ⟨_,expo,v⟩ := live
  have b := l.next t.toAdjusted a
  have c := t.true_boot a h
  obtain ⟨_,x,rfl⟩ := h
  obtain ⟨_,y,rfl⟩ := k
  obtain ⟨le,ge⟩ := (Spin.exposedShift (t.sail.tight t.squeeze) t.full v
    (t.sail.coversVacant _ l.allowed l.spare l.width v _ _ t.squeeze)
    (fun i => (g i).ray) expo a.toMark b.toMark a.spare b.spare l.fits x y).slide
      (Ble.minute f) (c.wr t.full red.left) (r.wr t.full red.right)
  constructor
  · intro e
    exact ((boots_iff t.full red.right _ _).mp (le ((boots_iff t.full red.left _ _).mpr e.le))).reverse rk
  · intro e
    exact (((boots_iff t.full red.left _ _).mp
      (ge ((boots_iff t.full red.right _ _).mpr e.ge))).reverse rh.symm).symm

end Stove
end Flue
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
