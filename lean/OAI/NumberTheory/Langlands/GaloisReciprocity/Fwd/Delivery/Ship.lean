module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Aim
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.SlotsEmitterAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Shipping marker readings

Convert calendar scores to the slot sample format. Assuming affordable supply.
-/

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open Combinatorics.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {U : Set Nat.Primes} {B : Box L} {w : ℝ} {p : Nat.Primes} {a b : ℝ}

open Samples ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace

variable {K : Packet} {k : Kit t}

section
variable {A D : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    [CompleteLattice D] [Ranked D] [CutOK D]

private lemma nspin (f : RankHom A D) (h : 0 < f.scale) (x y : Score2 A) :
    (f.mapScore2 x).npair (f.mapScore2 y) = x.npair y := by
  rw [Score.npair, RankHom.toScore_mapScore2, RankHom.toScore_mapScore2, RankHom.pair_mapScore,
    ← map_top f.toBoundedLatticeHom, RankHom.rk_apply, mul_div_mul_left _ _ h.ne']
  rfl

private lemma nlaw (f : RankHom A D) (h : 0 < f.scale) (x : Score2 A) :
    (f.mapScore2 x).nlaw = x.nlaw := by
  rw [Score.nlaw, Score.nlaw, RankHom.toScore_mapScore2, RankHom.law_mapScore, smul_smul,
    ← map_top f.toBoundedLatticeHom, RankHom.rk_apply,
    ← ENNReal.ofReal_mul' h.le, mul_inv_rev, mul_assoc, inv_mul_cancel₀ h.ne', mul_one]

def revertUnit (z : A) : RankHom (RankUnit z) (RankIcc (bot_le : ⊥ ≤ z)) where
  toFun x := ⟨x.val, bot_le, x.le⟩
  map_bot' := rfl
  map_top' := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  scale := rk z
  scale_nonneg := rk_nonneg z
  rk_apply' x := by
    rw [RankIcc.rk_eq]
    change rk x.val - _ = _
    rw [RankUnit.rk_val, rk_bot, sub_zero]

def unitStrip {z : A} (X : Strip (RankUnit z)) : IntervalStrip z :=
  fun i c => (revertUnit z).mapScore2 (X i c)

private lemma unit_frames {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {z : A} (h : 0 < rk z) {s} (F : TimeFrame (RankUnit z) M s) :
    ∃ G : TimeFrame (RankIcc (bot_le : ⊥ ≤ z)) M s,
      ∀ X v, F.Realizes X v → G.Realizes (unitStrip X) v := by
  have e : 0 < (revertUnit z).scale := h
  let G : TimeFrame (RankIcc (bot_le : ⊥ ≤ z)) M s := {
    E := F.E
    eval := fun v e => (revertUnit z).mapScore2 (F.eval v e)
    basis := F.basis
    inner := F.inner
    pair := fun _ _ _ _ => (nspin _ e ..).trans (F.pair ..)
    law := by
      intro v u
      dsimp only
      rw [nlaw _ e, nspin _ e]
      exact F.law v u
  }
  exact ⟨G, fun _ _ hX i hi b => congrArg _ (hX i hi b)⟩

private lemma Hits.standardUnit {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {z : A} {read : Icon t → Score2 (RankUnit z)} {v : M}
    (h : Hits k read v) : Standard (unitStrip (k.strip read)) := by
  have hz : 0 < rk z := by
    refine (rk_nonneg z).lt_of_ne ?_
    intro e
    have := h.mass
    rw [RankUnit.rk_eq, ← e, div_zero] at this
    exact zero_ne_one this
  refine standard_of_realized ?_ h.norm
  intro s
  obtain ⟨F,hF⟩ := h.frames s
  obtain ⟨G,hG⟩ := unit_frames hz F
  exact ⟨G, hG _ _ hF⟩

end

def listen (k : Kit t) (w : ℝ) : Readings P L where
  toSlotScalar := t.slotScalar w
  gen B := unitStrip (k.strip (day t w B))
  spec p r B := unitStrip (k.strip (night t w B p 0 r 0))

namespace On

variable (h : On K k)
include h

private lemma couple (hb : B.mass < w) (hp : p ∈ K.sig.good) (hab : a < b) (j) :
    Coupling (K.sig.rho p j) (unitStrip (k.strip (night t w B p a b 0)))
      (unitStrip (k.strip (night t w B p a b j))) := by
  rw [show K.sig.rho p j = ⟪K.v p 0, K.v p j⟫_ℂ by rw [h.pkt.gram hp, sub_zero]]
  refine coupling_of_realized fun s => ?_
  obtain ⟨F,hF⟩ := h.kit.wet _ _ _ _ _ hb hp hab s
  obtain ⟨G,hG⟩ := unit_frames (by
    rw [h.wet_rk hb p hab]
    exact mul_pos (sub_pos.mpr hab) B.mass_pos) F
  exact ⟨G, hG _ _ (hF 0).realizes, hG _ _ (hF j).realizes⟩

private lemma projects (p) {u} (hu : 0 < u) (huw : u ≤ w) :
    Projects (listen k w) (listen k u) (t.radTG p u w) where
  toProjects := h.tape.slotScalar_projects p hu.le huw
  gen hb i c s := h.project p hb huw i c s

variable [ETape.SlotRichAPI]

private lemma valid (hw : 0 < w) (q : Probe L)
    (supply : ∃ Cheap, Affordable (t.slotScalar w) q Cheap ∧
        ∀ i c s, Cheap (((k.marker i c).ge s).dry w)) :
    Samples.Valid (listen k w) q K.sig where
  toRich := ETape.SlotRichAPI.rich h.tape hw K.sig.good
  standard hb := (h.dry hb).standardUnit
  gen_mono le hc i c s :=
    (h.approved i c s).travels.larger ((mass_mono le).trans_lt hc) hc le
  specializes hb hp hr :=
    ⟨(h.wet hb hp hr 0).standardUnit, h.specializes hb hp hr⟩
  couples {_ _ _ _ j} hb hc hp hl :=
    ⟨_, (h.wet hb hp hl.pos j).standardUnit, h.couple hb hp hl.pos j,
      h.lens_slot hb hc hp hl, fun i c s => (h.approved i c s).travels.lens hb hc hp hl⟩
  affordable := supply

public theorem ship (q : Probe L) (hq : q.Valid)
    (supply : ∀ {w : ℝ}, 0 < w →
      ∃ Cheap, Affordable (t.slotScalar w) q Cheap ∧
        ∀ i c s, Cheap (((k.marker i c).ge s).dry w)) :
    HasSamples P K.sig := by
  refine ⟨L, q, fun n => listen k (n+1), hq, ?_, fun _ => rfl, fun _ => h.mult, ?_⟩
  · intro n
    exact h.valid (by positivity) q (supply (by positivity))
  · intro n m hnm
    exact ⟨_, h.projects default (by positivity) (by gcongr)⟩

end On

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery
