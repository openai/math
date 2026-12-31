module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Slit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Paper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-! # Arrows from a raw tape -/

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
variable (q : Cert k X)

/-- Evaluation to the raw slot. -/
def ev (w) (f) : Mor (q.paper w).obj ((J w f).bundle X).obj :=
  Sq.arrow (fun _ : True => (q.roll w).obj) (fun hf => (q.slit hf).obj)
    (q.C.obj ◁ₐ l.eval w f)

/-- Radix on raw tape. -/
def radT (p : Nat.Primes) (u w) : Mor (q.paper u).obj (q.paper w).obj :=
  (q.roll u).obj.send (q.roll w).obj (q.C.obj ◁ₐ t.radT p u w)

variable {w u v : ℝ} {f g : Profile G} {p : Nat.Primes}

lemma ev_seed (hf : l.SlotOK w f) (hw : 0 ≤ w) (x : X.Cut) :
    (((q.C.tensor (t.T w)).map (q.C.tensor (l.slots.slot w f)))
      (q.C.obj ◁ₐ l.eval w f)).push (q.sec w x) ≤ l.seedJet m.sample w f q.C (q.pre x) := by
  obtain ⟨D,hD⟩ := hf.exists_port
  have h : l.eval w f = D.ev t w ≫ₐ l.portMap D w f := by
    cases D with
    | tape => exact (Mor.aid_seq _).symm
    | slot B => exact (k.slots.ev_boxMap B hf hD hw).symm
  rw [k.est.seed_push hf hD (q.core x), fiberLeft, h, Bundle.map_seq _ (D.S t w),
    wl_seq, Mor.seq_push]
  exact Mor.push_mono _ (le_sup_left.trans
    ((k.spec.lift hD.fits).image_le (q.core x) hw))

lemma square_ev (hf : l.SlotOK w f) (hw : 0 ≤ w) :
    (q.roll w).obj.Square (q.slit hf).obj
      (q.C.obj ◁ₐ l.eval w f) (q.ev w f) := by
  refine Sq.square_arrow (fun _ : True => (q.roll w).obj)
    (fun h => (q.slit h).obj) trivial hf (Sq.Carries.obj ?_)
  constructor
  · rw [q.roll_lo hw, q.slit_lo]; exact q.ev_seed hf hw _
  · rw [q.roll_hi hw, q.slit_hi]; exact q.ev_seed hf hw _

lemma ev_view (hf : l.SlotOK w f) (hw : 0 ≤ w) (x : X.Cut) :
    ((q.paper w).map ((J w f).bundle X) (q.ev w f)).push (q.view w x) ≤
      (J w f).g.sub x := by
  rw [(q.square_ev hf hw).gen.push_le_iff, q.pull_view hw, q.slit_pull]
  exact q.ev_seed hf hw x

lemma radT_sec (hp : p ∈ t.uses) (hu : 0 ≤ u) (h : u ≤ w) (x : X.Cut) :
    (((q.C.tensor (t.T u)).map (q.C.tensor (t.T w)))
      (q.C.obj ◁ₐ t.radT p u w)).pull (q.sec w x) = q.sec u x := by
  rw [fiberLeft]
  exact (k.pair.pull_sections hu (hu.trans h) (p := t.radTG p u w)
    (Filter.Eventually.of_forall fun _ _ =>
      (k.setup.label.kernel_rad_pull k.tape hp hu h _).symm)
    (q.core x)).symm

lemma square_radT (hp : p ∈ t.uses) (hu : 0 ≤ u) (h : u ≤ w) :
    (q.roll u).obj.Square (q.roll w).obj (q.C.obj ◁ₐ t.radT p u w) (q.radT p u w) := by
  apply Sq.square_send
  apply Sq.Carries.obj
  constructor
  · rw [q.roll_lo hu, q.roll_lo (hu.trans h), Mor.push_le_iff, q.radT_sec hp hu h]
  · rw [q.roll_hi hu, q.roll_hi (hu.trans h), Mor.push_le_iff, q.radT_sec hp hu h]

lemma radT_monic (hp : p ∈ t.uses) (hu : 0 ≤ u) (h : u ≤ w) :
    (q.radT p u w).Monic := by
  rw [← (q.paper u).monic_map_iff (q.paper w)]
  apply (q.square_radT hp hu h).gen.monic
  rw [q.roll_lo hu, q.roll_lo (hu.trans h), q.radT_sec hp hu h]

lemma radT_self (hp : p ∈ t.uses) (hu : 0 ≤ u) :
    q.radT p u u = aid _ :=
  (q.square_radT hp hu le_rfl).uniq (q.roll u).obj.square_aid
    (by rw [k.tape.radT_self hp hu, tMap_aid]; rfl)

lemma radT_trans (hp : p ∈ t.uses) (hu : 0 ≤ u) (a : u ≤ v) (b : v ≤ w) :
    q.radT p u v ≫ₐ q.radT p v w = q.radT p u w :=
  ((q.square_radT hp hu a).seq (q.square_radT hp (hu.trans a) b)).uniq
    (q.square_radT hp hu (a.trans b)) (by rw [← wl_seq, k.tape.radT_trans hp hu a b])

lemma radT_comm (hp : p ∈ t.uses) {p'} (hp' : p' ∈ t.uses) (hu : 0 ≤ u)
    {v'} (a : u ≤ v) (a' : u ≤ v') (e : v - u = w - v') :
    q.radT p u v ≫ₐ q.radT p' v w = q.radT p' u v' ≫ₐ q.radT p v' w := by
  have b : v ≤ w := by linarith
  have b' : v' ≤ w := by linarith
  exact ((q.square_radT hp hu a).seq (q.square_radT hp' (hu.trans a) b)).uniq
    ((q.square_radT hp' hu a').seq (q.square_radT hp (hu.trans a') b'))
    (by rw [← wl_seq, ← wl_seq, k.tape.radT_comm hp hp' hu a a' e])

lemma ev_res (hf : l.SlotOK w f) (hg : l.SlotOK w g) (b : g ≤ f) (hw : 0 ≤ w) :
    q.ev w f ≫ₐ q.res w f g = q.ev w g :=
  ((q.square_ev hf hw).seq (q.square_res hf hg b)).uniq (q.square_ev hg hw)
    (by rw [← wl_seq, k.slots.eval_res ⟨hg,hf,b⟩ hw])

lemma ev_rad (hf : l.SlotOK u f) (hp : p ∈ t.uses) (hu : 0 ≤ u) (a : u ≤ w) :
    q.ev u f ≫ₐ q.rad p u w f = q.radT p u w ≫ₐ q.ev w f :=
  ((q.square_ev hf hu).seq (q.square_rad hf hp a)).uniq
    ((q.square_radT hp hu a).seq (q.square_ev (k.mono hf a) (hu.trans a)))
    (by rw [← wl_seq, ← wl_seq, k.slots.eval_rad hp hf hu a])

variable {q} {r : Cert k Y} {a : Mor q.wire r.wire} {b : Mor X.obj Y.obj}

lemma Square.ev (h : q.Square r a b) (hf : l.SlotOK w f) (hw : 0 ≤ w) :
    q.ev w f ≫ₐ (J w f).c.map b = q.paperMap r a w ≫ₐ r.ev w f :=
  ((q.square_ev hf hw).seq (h.slit hf)).uniq
    ((h.paper hw).seq (r.square_ev hf hw))
    ((wl_seq_wr ..).trans (wr_seq_wl ..).symm)

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
