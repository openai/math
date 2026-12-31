module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Cert
public import OAI.NumberTheory.Langlands.Sq.SqArrow
public import OAI.NumberTheory.Langlands.FundamentalCurve.SeedDegree

/-! # Arrows on raw slots -/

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

lemma Kit.est (k : Kit l m) : SlotEstimates l m.sample where
  toExtendedDegreeLaws := k.estLaws
  covers := by let := k.prices.ambient; exact k.setup.covered
  ambient := k.prices.slots
  setup := k.setup

namespace Cert

variable {k : Kit l m}
variable {X Y : m.H.Bundle}
variable (q : Cert k X)

def res (w) (f g) :
    Mor ((J w f).bundle X).obj ((J w g).bundle X).obj :=
  Sq.arrow (fun hf => (q.slit hf).obj) (fun hg => (q.slit hg).obj)
    (q.C.obj ◁ₐ l.slots.res w f g)

def rad (p : Nat.Primes) (u w) (f) :
    Mor ((J u f).bundle X).obj ((J w f).bundle X).obj :=
  Sq.arrow (fun hf => (q.slit hf).obj) (fun hg => (q.slit hg).obj)
    (q.C.obj ◁ₐ l.slots.rad p u w f)

variable {w u v : ℝ} {f g : Profile G} {p : Nat.Primes}

lemma res_hi (hf : l.SlotOK w f) (hg : l.SlotOK w g) (h : g ≤ f) :
    (q.C.obj ◁ₐ l.slots.res w f g).push (q.slit hf).obj.hi = (q.slit hg).obj.hi := by
  rw [← SSQ.sat_hi, ← SSQ.sat_hi, slit_hi, slit_hi]
  exact k.est.seed_res_sat ⟨hg,hf,h⟩ (q.code X.rational_top)

lemma res_lo (hf : l.SlotOK w f) (hg : l.SlotOK w g) (h : g ≤ f) :
    (q.C.obj ◁ₐ l.slots.res w f g).push (q.slit hf).obj.lo = (q.slit hg).obj.lo := by
  rw [← SSQ.sat_lo, ← SSQ.sat_lo, slit_lo, slit_lo]
  exact k.est.seed_res_sat ⟨hg,hf,h⟩ (q.code X.rational_bot)

lemma square_res (hf : l.SlotOK w f) (hg : l.SlotOK w g) (h : g ≤ f) :
    (q.slit hf).obj.Square (q.slit hg).obj
      (q.C.obj ◁ₐ l.slots.res w f g) (q.res w f g) := by
  unfold res
  exact Sq.square_arrow (fun hf => (q.slit hf).obj) (fun hg => (q.slit hg).obj) hf hg ⟨(q.res_lo hf hg h).le,(q.res_hi hf hg h).le⟩

lemma res_epic (hf : l.SlotOK w f) (hg : l.SlotOK w g) (h : g ≤ f) :
    (q.res w f g).Epic :=
  (q.square_res hf hg h).epic (q.res_hi hf hg h)

lemma rad_hi (hf : l.SlotOK u f) (hp : p ∈ t.uses) (h : u ≤ w) :
    (q.C.obj ◁ₐ l.slots.rad p u w f).pull (q.slit (k.mono hf h)).obj.hi =
      (q.slit hf).obj.hi := by
  rw [← SSQ.sat_hi, ← SSQ.sat_hi,
    ← (q.slit _).rat_hi.sat_pull (q.C.tensor (l.slots.slot u f)), fiberLeft,
    slit_hi, slit_hi, k.est.seed_rad hf (q.core _) hp h]

lemma rad_lo (hf : l.SlotOK u f) (hp : p ∈ t.uses) (h : u ≤ w) :
    (q.C.obj ◁ₐ l.slots.rad p u w f).pull (q.slit (k.mono hf h)).obj.lo =
      (q.slit hf).obj.lo := by
  rw [← SSQ.sat_lo, ← SSQ.sat_lo,
    ← (q.slit _).rat_lo.sat_pull (q.C.tensor (l.slots.slot u f)), fiberLeft,
    slit_lo, slit_lo, k.est.seed_rad hf (q.core _) hp h]

lemma square_rad (hf : l.SlotOK u f) (hp : p ∈ t.uses) (h : u ≤ w) :
    (q.slit hf).obj.Square (q.slit (k.mono hf h)).obj
      (q.C.obj ◁ₐ l.slots.rad p u w f) (q.rad p u w f) := by
  exact Sq.square_arrow (fun hf => (q.slit hf).obj) (fun hg => (q.slit hg).obj)
    hf (k.mono hf h) ⟨Mor.push_le_iff.mpr (q.rad_lo hf hp h).ge,
      Mor.push_le_iff.mpr (q.rad_hi hf hp h).ge⟩

lemma rad_monic (hf : l.SlotOK u f) (hp : p ∈ t.uses) (h : u ≤ w) :
    (q.rad p u w f).Monic :=
  (q.square_rad hf hp h).monic (q.rad_lo hf hp h)

lemma res_push (hf : l.SlotOK w f) (hg : l.SlotOK w g) (h : g ≤ f) (x : X.Cut) :
    (((J w f).bundle X).map ((J w g).bundle X) (q.res w f g)).push
      ((J w f).g.sub x) = (J w g).g.sub x := by
  rw [(q.square_res hf hg h).gen.push, q.slit_pull, fiberLeft,
    k.est.seed_res ⟨hg,hf,h⟩ (q.core x), ← q.slit_pull hg, Sq.push_pull]

lemma rad_pull (hf : l.SlotOK u f) (hp : p ∈ t.uses) (h : u ≤ w) (x : X.Cut) :
    (((J u f).bundle X).map ((J w f).bundle X) (q.rad p u w f)).pull
      ((J w f).g.sub x) = (J u f).g.sub x := by
  apply (q.slit hf).gen.pull_injective
  rw [(q.square_rad hf hp h).gen.pull_pull, q.slit_pull, fiberLeft,
    k.est.seed_rad hf (q.core x) hp h, ← q.slit_pull hf]
  exact inf_eq_left.mpr (Sq.pull_le_hi ..)

lemma res_self (hf : l.SlotOK w f) : q.res w f f = aid _ :=
  (q.square_res hf hf le_rfl).uniq (q.slit hf).obj.square_aid
    (by rw [k.slots.res_self hf, tMap_aid]; rfl)

lemma res_res (hf : l.SlotOK w f) (hg : l.SlotOK w g)
    {e} (he : l.SlotOK w e) (h : g ≤ f) (h' : e ≤ g) :
    q.res w f g ≫ₐ q.res w g e = q.res w f e :=
  ((q.square_res hf hg h).seq (q.square_res hg he h')).uniq
    (q.square_res hf he (h'.trans h))
    (by rw [← wl_seq, k.slots.res_trans ⟨he,hg,h'⟩ ⟨hg,hf,h⟩])

lemma rad_self (hf : l.SlotOK u f) (hp : p ∈ t.uses) :
    q.rad p u u f = aid _ :=
  (q.square_rad hf hp le_rfl).uniq (q.slit hf).obj.square_aid
    (by rw [k.slots.rad_self hp hf, tMap_aid]; rfl)

lemma rad_trans (hf : l.SlotOK u f) (hp : p ∈ t.uses) (a : u ≤ v) (b : v ≤ w) :
    q.rad p u v f ≫ₐ q.rad p v w f = q.rad p u w f :=
  ((q.square_rad hf hp a).seq (q.square_rad (k.mono hf a) hp b)).uniq
    (q.square_rad hf hp (a.trans b)) (by rw [← wl_seq, k.slots.rad_trans hp hf a b])

lemma rad_comm (hf : l.SlotOK u f) (hp : p ∈ t.uses) {p'} (hp' : p' ∈ t.uses)
    {v'} (a : u ≤ v) (a' : u ≤ v') (e : v - u = w - v') :
    q.rad p u v f ≫ₐ q.rad p' v w f = q.rad p' u v' f ≫ₐ q.rad p v' w f := by
  have b : v ≤ w := by linarith
  have b' : v' ≤ w := by linarith
  exact ((q.square_rad hf hp a).seq (q.square_rad (k.mono hf a) hp' b)).uniq
    ((q.square_rad hf hp' a').seq (q.square_rad (k.mono hf a') hp b'))
    (by rw [← wl_seq, ← wl_seq, k.slots.rad_comm hp hp' hf a a' e])

lemma rad_res (hf : l.SlotOK u f) (hg : l.SlotOK u g) (b : g ≤ f)
    (hp : p ∈ t.uses) (a : u ≤ w) :
    q.rad p u w f ≫ₐ q.res w f g = q.res u f g ≫ₐ q.rad p u w g :=
  ((q.square_rad hf hp a).seq (q.square_res (k.mono hf a) (k.mono hg a) b)).uniq
    ((q.square_res hf hg b).seq (q.square_rad hg hp a))
    (by rw [← wl_seq, ← wl_seq, k.slots.rad_res hp ⟨hg,hf,b⟩ a])

variable {q} {r : Cert k Y} {a : Mor q.wire r.wire} {b : Mor X.obj Y.obj}

lemma Square.res (h : q.Square r a b)
    (hf : l.SlotOK w f) (hg : l.SlotOK w g) (hg' : g ≤ f) :
    q.res w f g ≫ₐ (J w g).c.map b = (J w f).c.map b ≫ₐ r.res w f g :=
  ((q.square_res hf hg hg').seq (h.slit hg)).uniq
    ((h.slit hf).seq (r.square_res hf hg hg')) ((wl_seq_wr ..).trans (wr_seq_wl ..).symm)

lemma Square.rad (h : q.Square r a b)
    (hf : l.SlotOK u f) (hp : p ∈ t.uses) (hu : u ≤ w) :
    q.rad p u w f ≫ₐ (J w f).c.map b = (J u f).c.map b ≫ₐ r.rad p u w f :=
  ((q.square_rad hf hp hu).seq (h.slit (k.mono hf hu))).uniq
    ((h.slit hf).seq (r.square_rad hf hp hu)) ((wl_seq_wr ..).trans (wr_seq_wl ..).symm)

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
