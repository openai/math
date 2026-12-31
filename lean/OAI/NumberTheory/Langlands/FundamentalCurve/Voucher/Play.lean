module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Schedule
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Cargo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormProto
import OAI.NumberTheory.Langlands.Mor.MonicOn
import OAI.NumberTheory.Langlands.MorMetric

/-! # Lifting between tapes -/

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

open bip

private lemma make_graph (A B C D : T.Bundle)
    (u : Mor A.obj C.obj) {v : Mor B.obj D.obj} (hv : v.Monic)
    (f : Mor C.obj D.obj) {z : (A.bip B).Cut}
    (rank : rk z = A.rank) (degree : (A.deg : EReal) ≤ (A.bip B).d z)
    (h : ((A.bip B).map (C.bip D) (bip.map u v)).push z ≤ (C.map D f).graph) :
    ∃ g, z = (A.map B g).graph := by
  rw [Bundle.map_bip_map, Mor.push_le_iff] at h
  have mo : z ⊓ fst.ker = ⊥ := by
    apply bot_unique
    rintro e ⟨he,k⟩
    rw [Mor.mem_ker] at k
    have a := h he
    simp [k] at a
    exact el_ext (by simpa using k) (((B.monic_map_iff D _).mpr hv) (by simpa using a.symm))
  have r : z.IsGraph := by
    have hm : fst.MonicOn z := disjoint_iff.mpr mo
    rw [Sb.isGraph_iff]
    refine ⟨eq_of_le_of_rk_ge le_top ?_,mo⟩
    rw [hm.rk_push,rank,Sb.rk_top]; exact le_rfl
  obtain ⟨g,rfl⟩ := r.exists_graph
  obtain ⟨g,rfl⟩ := (A.integral_iff_le_d_graph B g).mpr degree
  exact ⟨g,rfl⟩

variable {k : Kit l m} {d : Depot a k} {X Y Z V : d.Coach}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}
variable [RelAPI]

namespace Lift

variable (h : Lift X Y) (x : On X w) (y : On Y w)

private lemma render (lit : y.Lit) :
    ∃ g, h.Plays x y g ∧
      (x.pair y).bridge.Cut ((X.pair Y).window w (fun i => (h.rel i).sb))
        (x.tape.map y.tape g).graph := by
  obtain ⟨z,hz,dz⟩ := (x.pair y).trace (fun i => (h.rel i).sb)
  have rank : rk z = x.tape.rank := by
    have := a.coherent
    calc
      _ = T.capacity w ((X.core.bip Y.core).sat (X.core.map Y.core h.core).graph).obj :=
        tendsto_nhds_unique hz.tendsto_rk (capacity
          (Bridge.socketPair_recover _ X.base Y.base h.rel _ h.lifts.recover) w)
      _ = _ := (capacity_graph ..).trans x.rank.symm
  have shows {f} (hf : l.SlotOK 0 f) := On.touch hz hf (h.mail_cut w hf)
  simp_rw [On.pair_ev] at shows
  obtain ⟨f,hf,v⟩ := lit
  obtain ⟨g,rfl⟩ := make_graph _ _ _ _ _ v _ rank
    (by rw [x.neutral.deg, EReal.coe_zero]; exact dz) (shows hf)
  exact ⟨g,(h.plays_iff ..).mpr (fun {_} hh => commute_of_graph (shows hh)),hz⟩

lemma exists_plays (lit : y.Lit) : ∃ g, h.Plays x y g :=
  let ⟨g,p,_⟩ := h.render x y lit
  ⟨g,p⟩

variable {h x y}

lemma Plays.eq {g} (hg : h.Plays x y g) (hf : l.SlotOK 0 f) :
    x.ev hf ≫ₐ h.slot w f = g ≫ₐ y.ev hf :=
  (h.plays_iff ..).mp hg hf

lemma Plays.same {h' : Lift X Y} {g g'} (hg : h.Plays x y g) (hg' : h'.Plays x y g')
    (e : h.core = h'.core) (lit : y.Lit) : g = g' := by
  obtain ⟨f,hf,v⟩ := lit
  rw [← v.cancel, ← hg.eq hf, ← hg'.eq hf, h.same h' e w hf]

lemma Plays.cut {g} (hg : h.Plays x y g) (lit : y.Lit) :
    (x.pair y).bridge.Cut ((X.pair Y).window w (fun i => (h.rel i).sb))
      (x.tape.map y.tape g).graph := by
  obtain ⟨_,hg',c⟩ := h.render x y lit
  exact (hg'.same hg rfl lit) ▸ c

lemma Plays.monic {g} (hg : h.Plays x y g) (lit : x.Lit) (hm : h.core.Monic) :
    g.Monic := by
  obtain ⟨f,hf,v⟩ := lit
  apply Mor.Monic.of_seq (g := y.ev hf)
  rw [← hg.eq hf]
  exact v.seq (h.monic hm w hf)

end Lift
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
