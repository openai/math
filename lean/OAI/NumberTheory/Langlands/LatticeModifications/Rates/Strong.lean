module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.RigHeats
public import OAI.NumberTheory.Langlands.LatticeModifications.Agency
public import OAI.NumberTheory.Langlands.LatticeModifications.RipeAPI
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.SparseGradeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.DetectorProof
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkRipe

/-!
# Readiness in the Agency
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}

open EN Real Compression _root_.Filter

variable {t : Tuner} {s : ℝ} {R : Reel c}


/-- Eventual microscope requirement common to both scales. -/
structure Loud (m : Micro) : Prop where
  fast : BrashM m
  resonant : Resonant m

lemma loud [ShellAPI] : ∀ᶠ m in comap Micro.M atTop, Loud m := by
  filter_upwards [brashM, ShellAPI.fire] with m hm hf
  exact ⟨hm,hf,by growth unfold [Micro.soot] [hm]⟩

namespace Band

variable {b : Band h R} {g : R.Groups} {D : ℝ}

structure Strong (b : Band h R) (m : Micro) (B D : ℝ) (g : R.Groups) : Prop
    extends b.Ready m B D where
  fast : BrashM m
  cash : Brash m B
  count : Fintype.card g.Color ≤ B
  loud : Loud b.zoom
  tame : b.zoom.lg^11 ≤ B

namespace Strong

variable (hs : b.Strong m B D g) {G : Geo K} {Q : Choir A G p}

include hs

lemma slot (hq : Q.Valid) (j) :
    (b.msg j).disp (G.pull (A 1)) 1 ∈ Set.Icc 0 B := by
  have h := (hs.loud.resonant.shell (hq.player 1) (hs.ripe j)).disp
  exact ⟨le_trans (by positivity) h.1, h.2.trans hs.tame⟩

lemma safe (hq : Q.Valid) (i) : b.energy Q m g i ≤ B^2 := by
  calc
    _ ≤ ∑ j : g.Part i, R.wt m j.val.1 * B :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hs.slot hq j).2 (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul,sq]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hs.total) hs.pos.le
      rw [Reel.total, ← Fintype.sum_fiberwise g.group]
      exact Finset.single_le_sum (f := fun i => ∑ j : g.Part i, R.wt m j.val.1)
        (fun _ _ => by positivity) (Finset.mem_univ i)

variable [SpliceAPI]

lemma inTune (hq : Q.Valid) {T : R.Film h p} (ht : Reel.Reasonable T D) (j) :
    Q.InTune b.zoom (b.msg j) (T j) :=
  hq.inTune hs.loud.resonant (hs.ripe j) (ht j).1 (ht j).2

lemma tune (hq : Q.Valid) {T : R.Film h p} (ht : Reel.Reasonable T D) (i) :
    (b.echo Q g T i).energy m = b.energy Q m g i := by
  refine (signal_energy _ (fun j : g.Part i => b.note Q j (T j)) m).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [Echo.energy,Reel.wt_eq, mul_assoc, ← (hs.inTune hq ht j).variance_eq]
  rfl


variable [BT.AptAPI.{0}] [TangentAPI.{0,0}] [ResidueKit.{0}]

lemma listens {f : Fleet A p} (hf : f.Rigorous) : b.Listens f m B D g := by
  intro C _ _ _ _ _ _ _ v hv i
  obtain ⟨q,rfl,hq⟩ := hf.represented hv
  let := hq.scalar
  have gsz := hs.safe hq.choir i
  refine ⟨detects (sparseGrade hq.studio) (by linarith [hs.cash.lo])
    (gsz.trans (by growth [hs.cash.lo])) ?_,fun ht => hs.tune hq.choir ht i⟩
  growth unfold [pot,workerClock,Micro.workerAmp] [hs.cash.lo,hs.fast,hs.cash.hi hs.fast]

end Strong

lemma valid [SpliceAPI] [BT.AptAPI.{0}] {r : Vault A h m B} {v : Vocalist A p C}
    (hs : r.b.Strong m B r.L r.g) (hv : v.Valid) : r.Valid v where
  singer := hv
  fast := hs.fast
  cash := hs.cash
  count := hs.count
  size := hs.safe hv.choir
  tunes hx := hs.tune hv.choir hx.2
  rank hx := by let := hv.scalar; exact Stock.rank hx.1 hv

end Band

/-- Conditions on the microscopic stock. -/
structure Stocked (h : Chassis c) (t : Tuner) (m : Micro) : Prop where
  loud : Loud m
  ripe (l r) : Ripe m (h.msg t m l r)

lemma stocked [ShellAPI] [RipeAPI] (h : Chassis c) (t : Tuner) :
    ∀ᶠ m in comap Micro.M atTop, Stocked h t m := by
  filter_upwards [loud, RipeAPI.ripe_msg h t] with m hl hr
  exact ⟨hl,hr⟩

lemma Stocked.strong {w : Stock m} {k : Hire w R} {g : R.Groups}
    (hs : Stocked h t m) (hk : k.RawFits g) :
    (k.raw t h).Strong m (rawCap m) m.coarse g where
  pos := by positivity
  size := by
    change rawCap m ≤ m.M
    have h : √m.lg ≤ m.lg := by growth [hs.loud.fast]
    growth unfold [rawCap] [h,hs.loud.fast]
  ripe j := hs.ripe _ _
  total := hk.total
  fast := hs.loud.fast
  cash := ⟨by growth unfold [rawCap] [hs.loud.fast],le_rfl⟩
  count := hk.colors
  loud := hs.loud
  tame := by
    change m.lg^11 ≤ rawCap m
    growth unfold [rawCap] [hs.loud.fast]

/-- Common readiness at heat scale s. -/
structure Warmup (h : Chassis c) (t : Tuner) (s : ℝ) : Prop where
  big : Big s
  ripe (i) : log (Nat.card (Ink.label t (h.Ax i) s)) ≤ s^(1.5 : ℝ) ∧
    ∀ k : ℕ, k ≤ s^(0.25 : ℝ) → RipeAt (Ink.zoom s) (body s) (Ink.msg t (h.Ax i) s k)
  loud : Loud (Ink.zoom s)
  stock (m : Micro) : Budget m s → Stocked h t m

lemma warmup [ShellAPI] [RipeAPI] (h : Chassis c) (t : Tuner) :
    ∀ᶠ s in atTop, Warmup h t s := by
  filter_upwards [big, eventually_all.mpr (fun i => Ink.prepared t (h.Ax i)),
    (tendsto_comap_iff.mpr Ink.tendsto_zoom_M).eventually loud,
    Budget.large (stocked h t)] with s hs hr hl hs'
  exact ⟨hs,hr,hl,hs'⟩

lemma Warmup.strong {q : Setup A t h s} (hs : Warmup h t s) (hq : q.Fits) :
    q.band.Strong q.m (cap s) (body s) q.g where
  pos := by positivity
  size := by
    change cap s ≤ (Ink.zoom s).M
    simp only [Ink.zoom,dite_eq_left hs.big.1]
    growth unfold [cap,pot] [hs.big]
  ripe j := (hs.ripe _).2 _ (hq.size.level_bound j)
  total := hq.size.total
  fast := (hs.stock _ hq.size.budget).loud.fast
  cash := hq.size.budget.brash hs.big
  count := hq.size.colors
  loud := hs.loud
  tame := by
    change (Ink.zoom s).lg^11 ≤ cap s
    rw [Ink.zoom_lg hs.big.1]
    growth unfold [cap,pot] [hs.big]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
