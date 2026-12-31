module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-! Wallet: iso on limiting fees survives tensoring with bounded wires. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine
open scoped Topology

abbrev Wire (M : Machine I) := ∀ i, M.N i

abbrev tensor (x y : Wire M) : Wire M := fun i => x i ⊗ₒ y i

def Funded (U : UFrame I) (x : Wire M) : Prop :=
  ∃ c, ∀ᶠ i in U.f, (M.bench i).rank (x i) ≤ c

variable {U : UFrame I} {L : Lamps M} {x y z : Wire M}

def Funded.spool (h : Funded U x) : Bench.thread U M.bench := ⟨x, h⟩

theorem Funded.tensor (hx : Funded U x) (hy : Funded U y) : Funded U (tensor x y) :=
  (hx.spool ⊗ₒ hy.spool).2

abbrev Telex (x y : Wire M) := ∀ i, (M.bench i).Arr (x i) (y i)

abbrev beam (L : Lamps M) (x : Wire M) (i : I) := (L i).eye.eval (x i)

abbrev Spare (U : UFrame I) (L : Lamps M) (x : Wire M) :=
  (plank U L).ok (beam L x)

abbrev Bright (L : Lamps M) := ∀ i, (L i).Balanced

variable (U) (b : Bright L)

def setting : Bench.Setting U M.bench where
  H i := (L i).H
  eye i := (L i).eye
  one := tendsto_const_nhds.congr' (Eventually.of_forall fun i => (b i).scale.symm)

variable {U}
include b in
theorem Funded.spare (h : Funded U x) : Spare U L x :=
  (setting U b).ok h.spool

def Wired (U : UFrame I) (f : Telex x y) : Prop :=
  ∀ᶠ i in U.f, (f i).IsIso

theorem Wired.funded {f : Telex x y} (h : Wired U f) : Funded U x ↔ Funded U y := by
  have e : ∀ᶠ i in U.f, (M.bench i).rank (x i) = (M.bench i).rank (y i) :=
    h.mono fun i hi => (M.bench i).rank_eq hi.iso
  exact ⟨fun ⟨c,hc⟩ => ⟨c, (e.and hc).mono fun _ p => p.1.symm.trans_le p.2⟩,
         fun ⟨c,hc⟩ => ⟨c, (e.and hc).mono fun _ p => p.1.trans_le p.2⟩⟩

theorem iso_square {C : Ac} {A B X Y : C} {f : Mor A B} {g : Mor X Y}
    {u : Mor A X} {v : Mor B Y}
    (hu : u.IsIso) (hv : v.IsIso) (h : f ≫ₐ v = u ≫ₐ g) :
    f.IsIso ↔ g.IsIso :=
  ⟨fun hf => Mor.IsIso.of_seq_right (h ▸ hf.seq hv) hu,
   fun hg => Mor.IsIso.of_seq_left (h.symm ▸ hu.seq hg) hv⟩

variable [Serre.Available.{0}]
abbrev Paid (U : UFrame I) (L : Lamps M) (f : Telex x y) :=
  ((plank U L).totalMap (beam L x) (beam L y) fun i => (L i).eye.map (f i)).IsIso

abbrev readWallet (hx : Funded U x) (hy : Funded U y) (f : Telex x y) :=
  (setting U b).arr (x := hx.spool) (y := hy.spool) f

theorem paid_iff (hx : Funded U x) (hy : Funded U y) (f : Telex x y) :
    Paid U L f ↔ (readWallet b hx hy f).IsIso :=
  iso_square ((plank U L).totalIso _ (hx.spare b)).hom_isIso
    ((plank U L).totalIso _ (hy.spare b)).hom_isIso
    ((plank U L).totalMap_hom _ _ (hx.spare b) (hy.spare b) _)

theorem Wired.read {f : Telex x y} (h : Wired U f)
    (hx : Funded U x) (hy : Funded U y) :
    (readWallet b hx hy f).IsIso :=
  (setting U b).plan.map_isIso _ _ (h.mono fun i hi => (L i).eye.view.map_isIso hi)

include b in
theorem paid_square {x' y' : Wire M} {f : Telex x y} {g : Telex x' y'}
    {u : Telex x x'} {v : Telex y y'} (hu : Wired U u) (hv : Wired U v)
    (hx : Funded U x) (hy : Funded U y)
    (h : ∀ᶠ i in U.f, f i ≫ₐ v i = u i ≫ₐ g i) :
    Paid U L f ↔ Paid U L g := by
  have a := hu.funded.mp hx; have c := hv.funded.mp hy
  rw [paid_iff b hx hy, paid_iff b a c]
  apply iso_square (hu.read b hx a) (hv.read b hy c)
  unfold readWallet
  erw [← Bench.Setting.seq, ← Bench.Setting.seq]
  exact (setting U b).same h

abbrev twr (f : Telex x y) (z : Wire M) : Telex (tensor x z) (tensor y z) :=
  fun i => (M.bench i).A.wr (f i) (z i)

abbrev twl (z : Wire M) (f : Telex x y) : Telex (tensor z x) (tensor z y) :=
  fun i => (M.bench i).A.wl (z i) (f i)

include b
variable {f : Telex x y} (hx : Funded U x) (hy : Funded U y) (hz : Funded U z)
include hx hy hz

theorem Paid.wr (h : Paid U L f) : Paid U L (twr f z) := by
  rw [paid_iff b (hx.tensor hz) (hy.tensor hz)]
  rw [paid_iff b hx hy] at h
  let w : (setting U b).Watts := fun i => (b i).runs.some
  exact (iso_square (w.zip hz.spool hx.spool).hom_isIso (w.zip hz.spool hy.spool).hom_isIso
    (w.zip_arr hz.spool (x := hx.spool) (y := hy.spool) f)).mp <|
    (w.right hz.spool).map_isIso h

theorem Paid.wl (h : Paid U L f) : Paid U L (twl z f) := by
  let r (x) : Telex (tensor z x) (tensor x z) :=
    fun i => (M.bench i).F.map (tBraid _ _).hom
  have w (x) : Wired U (r x) :=
    Eventually.of_forall fun i => (M.bench i).F.map_isIso (tBraid _ _).hom_isIso
  exact (paid_square b (w x) (w y) (hz.tensor hx) (hz.tensor hy)
    (Eventually.of_forall fun i => (M.bench i).A.wl_braid ..)).mpr (h.wr b hx hy hz)

omit hx hy hz [Serre.Available.{0}] in
theorem Spare.funded (h : Spare U L x) : Funded U x := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, h.mono fun i hi => by simpa only [beam, Bench.Eye.len_eval, (b i).scale, one_mul] using hi⟩
