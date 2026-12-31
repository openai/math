module

import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Seam.HemCost
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
import OAI.NumberTheory.Langlands.ULPlan.TotalJump
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Live tests along the smaller inclusion

Compare lit sheet readers along the graded inclusion.
The length gap tends to zero by positive laws on both lanes,
so these readers agree even as totalized off bounded sequences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Seam
open scoped Ac Topology
open Supply Filter

variable {I : Type}

section
variable {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {X Y : ∀ i, C i}

private abbrev Level (U : UFrame I) (X Y : ∀ i, C i) : Prop :=
  Tendsto (fun i => len _ (X i) - len _ (Y i)) U.f (𝓝 0)

private lemma also (l : Level U X Y) (hx : (U.ranked C).ok X) :
    (U.ranked C).ok Y := by
  rw [U.ranked_ok] at *
  obtain ⟨b,hb⟩ := hx
  refine ⟨b+1, ?_⟩
  filter_upwards [hb, l.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))]
    with i hi e
  change -1 < _ - _ at e
  linarith

private lemma same (l : Level U X Y) : (U.ranked C).ok X ↔ (U.ranked C).ok Y :=
  ⟨also l, also (by simpa using l.neg)⟩

variable [Serre.Available.{0}]

private lemma length (l : Level U X Y) :
    len _ ((U.ranked C).totalObj X) = len _ ((U.ranked C).totalObj Y) := by
  by_cases h : (U.ranked C).ok X
  · rw [ULPlan.totalObj_eq _ X h, ULPlan.totalObj_eq _ Y ((same l).mp h)]
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((U.ranked_transfers C _).sub (U.ranked_transfers C _)) l)
  · simp [ULPlan.totalObj, h, (same l).not.mp h]

private lemma total_iso (l : Level U X Y)
    (f : ∀ i, Mor (X i) (Y i))
    (hf : ∀ᶠ i in U.f, ∃ r, f i ≫ₐ r = aid _) :
    ((U.ranked C).totalMap _ _ f).IsIso := by
  let g := fun i => Classical.epsilon (fun r => f i ≫ₐ r = aid _)
  have hg : (U.ranked C).totalMap _ _ f ≫ₐ (U.ranked C).totalMap _ _ g = aid _ := by
    rw [ULPlan.totalMap_seq _ _ _ _ _ _ (fun h _ => also l h), ← ULPlan.totalMap_aid]
    exact ULPlan.totalMap_congr _ (hf.mono fun _ e => Classical.epsilon_spec e)
  have hm : ((U.ranked C).totalMap _ _ f).Monic := by
    intro x y e
    rw [← Mor.aid_apply x, ← Mor.aid_apply y, ← hg, Mor.seq_apply, Mor.seq_apply, e]
  exact hm.isIso ((len_faithful _).epic_iff.mpr (((len _).rk_monic hm).trans (length l)))

end

variable {M : Machine I} {r : M.Gearing}

abbrev red (v : Viewer M) (r : M.Gearing) : Viewer (M.regear r) :=
  ⟨v.lamp, v.mask⟩

variable (f : M.Seam r) (s : Station I) (v : Viewer M)

structure Plays : Prop where
  works : f.Works s
  lhs : Beam s M v.lamp
  rhs : Beam s (M.regear r) v.lamp
  scale i : (v.lamp i).eye.scale = 1

def bulb (p : Sheet M.N Idle) (i) :
    Mor (v.obj p.box i) ((red v r).obj p.box i) :=
  (v.lamp i).eye.eval.map ((f i).pkt (p.box i))

variable {f s v}

private lemma level (h : f.Plays s v)
    (p : Sheet M.N Idle) (l : Lit s (bareHead s.F) p) :
    Level s.U (v.obj p.box) ((red v r).obj p.box) := by
  apply (gap h.works h.lhs h.rhs l).congr
  intro i
  erw [Bench.Eye.len_eval, Bench.Eye.len_eval, h.scale i, one_mul, one_mul]; rfl

variable [Serre.Available.{0}]

def glowMap (f : M.Seam r) (U : UFrame I) (v : Viewer M) (p : Sheet M.N Idle) :
    Mor ((v.reader U).obj p) (((red v r).reader U).obj p) :=
  (U.ranked _).totalMap _ _ (f.bulb v p)

lemma Plays.iso (h : f.Plays s v)
    {p : Sheet M.N Idle} (l : Lit s (bareHead s.F) p) :
    (f.glowMap s.U v p).IsIso := by
  apply total_iso (level h p l)
  filter_upwards [h.works] with i hi
  obtain ⟨k,hk⟩ := hi.2.1.pkt (p.box i)
  refine ⟨(v.lamp i).eye.eval.map k, ?_⟩
  erw [bulb, ← AF.map_seq, hk, AF.map_aid]

lemma Plays.square (h : f.Plays s v)
    {p q : Sheet M.N Idle} (a : Lit s (bareHead s.F) p) (b : Lit s (bareHead s.F) q)
    {x : MX M p.box q.box} {y : MX (M.regear r) p.box q.box}
    (e : f.Sews s.U x y) :
    (v.reader s.U).map p q x ≫ₐ f.glowMap s.U v q =
      f.glowMap s.U v p ≫ₐ ((red v r).reader s.U).map p q y := by
  erw [ULPlan.totalMap_seq, ULPlan.totalMap_seq]
  · refine ULPlan.totalMap_congr _ ?_
    filter_upwards [h.works,e] with i hi ei
    have z := hi.1.mat_eval (x.val i (v.mask i))
    change _ = (v.lamp i).eye.eval.map _ ≫ₐ (v.lamp i).eye.map (y.val i (v.mask i)).eval
    erw [ei, bulb, ← Bench.Eye.map_passive, ← Bench.Eye.map_passive, ← Bench.Eye.map_seq,
      ← Bench.Eye.map_seq, z]
    rfl
  · exact fun hp _ => also (level h p a) hp
  · exact fun _ hq => (same (level h q b)).mpr hq

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Seam
