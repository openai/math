module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Meter
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Outgoing
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.MassBasic

/-!
# The output estimate

Uniformity over observation indices follows from phase bounds on the
low object and fixed finite format.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Tape

open Gauge Filter
open scoped Ac

variable {s t : Format}

abbrev arrow (b : Tape s t) := b.r.play b.q.run.p b.q.sound.battery

abbrev price (b : Tape s t) := b.x.x.price

lemma range (b : Tape s t) : b.price.Icc (-1) 2 b.listen := by
  have y := b.x.good.projects.phases b.fits.pos
  have z := ((b.x.C.triCat.coneObj_tri b.arrow.untri).choose_spec).ext
  have r := b.price.high_right z y.1
    (b.x.good.projects.phases (b.x.good.pos _)).1 (by norm_num)
  have c := b.price.cut (1/2) (b.x.C.triCat.coneObj b.arrow.untri)
  have l := b.price.high_right c.ext r c.1 (by norm_num)
  exact ⟨fun _ p => b.price.high_mono l (p.le.trans (by norm_num)),
    b.price.low_mono c.2.1 (by norm_num)⟩

def fee (b : Tape s t) := b.price.mass b.listen - b.d.size

def pulse (l : s.Label) (j : ℤ) (b : Tape s t) :=
  len _ (obs (b.x.x.screen.view l) b.listen j)

def slot (s : Format) : Finset ℤ :=
  Finset.Icc (-(s.depth:ℤ) - 4) (s.depth + 4)


lemma off (l : s.Label) (j : ℤ) (b : Tape s t) (h : j ∉ slot s) :
    pulse l j b = 0 := by
  have f := b.x.good.projects.forward l
  apply (len _).isZero
  rw [slot,Finset.mem_Icc,not_and_or] at h
  rcases h with h | h
  · have : (j:ℝ) < -(s.depth:ℝ) - 4 := by exact_mod_cast lt_of_not_ge h
    exact f.below b.range.2 j (by linarith)
  · have : (s.depth:ℝ) + 4 < j := by exact_mod_cast lt_of_not_ge h
    exact f.above b.range.1 j (by linarith)


structure Ending (s t : Format) extends Tape s t where
  k : Mor r.tgt (x.C.triCat.pack toTape.listen)
  low : IsLow x.x.price toTape.arrow k

abbrev Ending.key (b : Ending s t) : Request b.x.base (b.q.run.p.wire ⊗ₒ b.d.reg) :=
  ⟨_, (b.r.widen b.q.run.p b.q.sound.battery).arrow ≫ₐ b.k⟩

abbrev Ending.mask (b : Ending s t) : b.x.x.layout.Mask (b.q.run.p.wire ⊗ₒ b.d.reg) :=
  fun l => b.q.run.p.second (b.d.masks l t.box)

def Ending.err (l : s.Label) (b : Ending s t) : ℝ :=
  len _ (b.x.x.seed.output b.key.arrow l).range.quot +
    (len _).sbDist (b.x.x.real.sub (b.mask l)) (b.x.x.seed.output b.key.arrow l).ker


lemma Ending.fits_mask (b : Ending s t) {e} (h : ∀ l, b.err l ≤ e) :
    b.x.x.Fits b.mask b.key e :=
  ⟨fun l => (le_add_of_nonneg_right ((len _).sbDist_nonneg _ _)).trans (h l),
   fun l => (le_add_of_nonneg_left ((len _).nonneg _)).trans (h l)⟩

variable [Serre.Available.{0}] [ScopeAPI] [BUP.Law]

lemma gap (s t : Format) : ∀ᶠ M in atTop, ∀ b : Tape s t, loss b.price b.arrow ≤ M * b.e := by
  refine ratio _ _ nn ?_
  intro g b h
  unfold loss
  rw [bar_add]
  obtain ⟨l,r⟩ := (run g b h).cleared.clears
  exact (add_nonpos l.le r.le)

lemma size (s t : Format) : ∀ᶠ M in atTop, ∀ b : Tape s t, b.fee ≤ M * b.e :=
  ratio _ _ nn fun g b h => (run g b h).mass

lemma obs_le (t : Format) (l : s.Label) (j : ℤ) (n : j ≠ 0) :
    ∀ᶠ M in atTop, ∀ b : Tape s t, pulse l j b ≤ M * b.e :=
  ratio _ _ nn fun g b h =>
    (((X g b).scope.pos_iff _).mp (run g b h).cleared.low l j n).le

lemma ending (t : Format) (l : s.Label) :
    ∀ᶠ M in atTop, ∀ b : Ending s t, b.err l ≤ M * b.e := by
  refine ratio _ _ (fun b => b.nn) ?_
  intro g b h
  let a i := (b i).toTape
  let w := run g a h
  have k : w.play.Reads (fun i => (b i).k) := fun i => (b i).low
  let f := w.wide.post w.play.low (fun i => (b i).k)
  have p := w.post.presents k
  unfold Ending.err
  rw [bar_add]
  exact add_nonpos ((f.epi l).mp (p.epi.epic l)).le
    (((f.ker l ((song g a h).second_coords (Q g a) _)).mp (p.ker l)).le)


public theorem output (s t : Format) [Finite s.Label] :
    ∀ᶠ M in atTop, ∀ b : Tape s t,
      b.d.Output b.r b.q.run.p b.q.sound.battery (M * b.e) := by
  have v : ∀ᶠ M in atTop, ∀ (l : s.Label) (j : ↥((slot s).erase 0)) (b : Tape s t),
      pulse l j b ≤ M * b.e :=
    eventually_all.mpr fun l => eventually_all.mpr fun j =>
      obs_le t l j (Finset.mem_erase.mp j.2).1
  filter_upwards [eventually_ge_atTop 0,gap s t,size s t,v,
    eventually_all.mpr (ending (s := s) t)] with M nn g m o e b
  refine ⟨loss_gap _ _ (g b), ?_, sub_le_iff_le_add'.mp (m b), b.range, ?_⟩
  · intro l j n
    by_cases h : j ∈ slot s
    · exact o l ⟨j,Finset.mem_erase.mpr ⟨n,h⟩⟩ _
    · exact (off l j b h).trans_le (mul_nonneg nn b.nn)
  · intro k hk
    exact Ending.fits_mask ⟨b,k,hk⟩ (fun l => e l _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Tape
