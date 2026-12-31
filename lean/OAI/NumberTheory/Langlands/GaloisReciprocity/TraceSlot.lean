module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Checkpoint
import Mathlib.Topology.Sequences
import OAI.NumberTheory.Langlands.Mor.GapAdj
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GapDepth
import OAI.NumberTheory.Langlands.PPTerm.TermNormal
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Horizontal translation of window formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {v : R.Place} {a b c d : ℝ} {X Y Z : R.C}

/-- Correspondence between subobjects of two window reductions,
by a variable-free PP term over the arithmetic. -/
def plain (v : R.Place) (a b : ℝ) : Page (fun _ : R.C => Empty) R.C :=
  ⟨v.reduce a b, fun x => x.elim⟩

def PlainPair (x : Sb (v.reduce a b X)) (y : Sb (v.reduce c d X)) : Prop :=
  ∃ t, x = (plain v a b).term t ∧ y = (plain v c d).term t

namespace PlainPair

variable {x x' : Sb (v.reduce a b X)} {y y' : Sb (v.reduce c d X)}

lemma top : PlainPair (⊤ : Sb (v.reduce a b X)) (⊤ : Sb (v.reduce c d X)) := ⟨.top,rfl,rfl⟩

lemma bot : PlainPair (⊥ : Sb (v.reduce a b X)) (⊥ : Sb (v.reduce c d X)) := ⟨.bot,rfl,rfl⟩

lemma sup (h : PlainPair x y) (h' : PlainPair x' y') : PlainPair (x ⊔ x') (y ⊔ y') := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := h'
  exact ⟨.sup s t, rfl,rfl⟩

lemma inf (h : PlainPair x y) (h' : PlainPair x' y') : PlainPair (x ⊓ x') (y ⊓ y') := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := h'
  exact ⟨.inf s t, rfl,rfl⟩

lemma push (h : PlainPair x y) (f : Mor X Y) :
    PlainPair (((v.reduce _ _).map f).push x) (((v.reduce _ _).map f).push y) := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact ⟨.map f t,rfl,rfl⟩

lemma pull (h : PlainPair x y) (f : Mor Y X) :
    PlainPair (((v.reduce _ _).map f).pull x) (((v.reduce _ _).map f).pull y) := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact ⟨.pre f t,rfl,rfl⟩

lemma range (f : Mor X Y) : PlainPair ((v.reduce a b).map f).range ((v.reduce c d).map f).range := by
  rw [←Mor.push_top, ←Mor.push_top]
  exact top.push f

private lemma reduce_proj (v : R.Place) (a b) (f : Mor X Y) :
    ((v.reduce a b).map f).range = ((v.reduce a b).map f.range.proj).ker ∧
    ((v.reduce a b).map f.range.proj).Epic := by
  have h : ExactA f f.range.proj := fun _ => f.range.proj_eq_zero
  obtain ⟨h₁,h₂⟩ := v.reduce_rightExact a b h f.range.proj_epic
  refine ⟨?_,h₂⟩
  ext y
  exact (h₁ y).symm

private lemma empty_occs (S : PP R.C) (o : PPOccs (fun _ : R.C => Empty)) :
    o.eval (S := S.toRawPP) (fun x => x.elim) = ⊤ := by
  induction o with
  | empty => rfl
  | var x => exact x.elim
  | pair l r hl hr =>
    rw [PPOccs.eval, hl, hr]
    exact S.prod_top_top

private lemma plain_kernel (v : R.Place) (t : PPTerm (fun _ : R.C => Empty) X) :
    ∃ (Y : R.C) (f : Mor X Y), ∀ a b, (plain v a b).term t = ((v.reduce a b).map f).ker := by
  obtain ⟨Y,Z,f,g,h⟩ := t.exists_pre_map
  refine ⟨_, f ≫ₐ g.range.proj, fun a b => ?_⟩
  specialize h (v.reduce a b).pp (fun x => x.elim)
  rw [empty_occs, PP.prod_top_top] at h
  refine h.trans ?_
  change ((v.reduce a b).map f).pull (((v.reduce a b).map g).push ⊤) = _
  rw [Mor.push_top, (reduce_proj ..).1, AF.map_seq, Mor.ker_seq]

private lemma wt_kernel (v : R.Place) (a b) (f : Mor X Y) :
    wt ((v.reduce a b).map f).ker =
    R.deg (v.reduce a b X) - (R.deg (v.reduce a b Y) - R.deg (v.reduce a b f.range.quot)) := by
  have h := Calibrate.add ((v.reduce a b).map f) ⊤
  have k := Calibrate.add ((v.reduce a b).map f.range.proj) ⊤
  rw [Mor.push_top, (reduce_proj ..).1, top_inf_eq, wt_deg (⊤ : Sb _), R.deg_top] at h
  rw [Mor.push_top, (reduce_proj ..).2.range, top_inf_eq,
    wt_deg (⊤ : Sb _), wt_deg (⊤ : Sb _), R.deg_top, R.deg_top] at k
  linarith only [h,k]

lemma weight (h : PlainPair x y) (ab : a ≤ b) (eq : d - c = b - a) : wt x = wt y := by
  have e (M : R.C) : R.deg (v.reduce a b M) = R.deg (v.reduce c d M) :=
    v.deg_reduce_translate M (t := c-a) (by ring) (by linarith) ab
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨Y,f,k⟩ := plain_kernel v t
  rw [k, k, wt_kernel, wt_kernel, e, e, e]

end PlainPair

attribute [local instance] RankMetric.topologicalLattice

open Filter Topology

/-- Metric closure of the variable-free PP correspondence. -/
def Halo (x : Sb (v.reduce a b X)) (y : Sb (v.reduce c d X)) : Prop :=
  ∃ f g, Tendsto f (atTop (α := ℕ)) (𝓝 x) ∧ Tendsto g atTop (𝓝 y) ∧ ∀ i, PlainPair (f i) (g i)

namespace Halo

variable {x x' : Sb (v.reduce a b X)} {y y' : Sb (v.reduce c d X)}

lemma plain (h : PlainPair x y) : Halo x y :=
  ⟨_,_,tendsto_const_nhds,tendsto_const_nhds,fun _ => h⟩

lemma top : Halo (⊤ : Sb (v.reduce a b X)) (⊤ : Sb (v.reduce c d X)) := plain .top

lemma bot : Halo (⊥ : Sb (v.reduce a b X)) (⊥ : Sb (v.reduce c d X)) := plain .bot

lemma sup (h : Halo x y) (h' : Halo x' y') : Halo (x ⊔ x') (y ⊔ y') := by
  obtain ⟨_,_,f,g,k⟩ := h
  obtain ⟨_,_,f',g',k'⟩ := h'
  exact ⟨_,_,f.sup_nhds f', g.sup_nhds g', fun i => (k i).sup (k' i)⟩

lemma inf (h : Halo x y) (h' : Halo x' y') : Halo (x ⊓ x') (y ⊓ y') := by
  obtain ⟨_,_,f,g,k⟩ := h
  obtain ⟨_,_,f',g',k'⟩ := h'
  exact ⟨_,_,f.inf_nhds f', g.inf_nhds g', fun i => (k i).inf (k' i)⟩

private lemma adj {M N : R.C} [Arith.IsTorsion M] [Arith.IsTorsion N] (m : Mor M N) :
    m.GapAdj := bite_gc m

lemma push (h : Halo x y) (m : Mor X Y) :
    Halo (((v.reduce _ _).map m).push x) (((v.reduce _ _).map m).push y) := by
  obtain ⟨_,_,f,g,k⟩ := h
  exact ⟨_,_,(adj _).push.continuousAt.tendsto.comp f,
    (adj _).push.continuousAt.tendsto.comp g, fun i => (k i).push m⟩

lemma pull (h : Halo x y) (m : Mor Y X) :
    Halo (((v.reduce _ _).map m).pull x) (((v.reduce _ _).map m).pull y) := by
  obtain ⟨_,_,f,g,k⟩ := h
  exact ⟨_,_,(adj _).pull.continuousAt.tendsto.comp f,
    (adj _).pull.continuousAt.tendsto.comp g, fun i => (k i).pull m⟩

lemma weight (h : Halo x y) (ab : a ≤ b) (eq : d - c = b - a) : wt x = wt y := by
  obtain ⟨_,_,f,g,k⟩ := h
  change rk x = rk y
  exact tendsto_nhds_unique_of_eventuallyEq
    (continuous_rk.continuousAt.tendsto.comp f)
    (continuous_rk.continuousAt.tendsto.comp g)
    (.of_forall fun i => (k i).weight ab eq)

lemma sp (s : Arith.Specialization v) [s.Good] [Arith.IsDense R] (A : R.Bundle) (z : A.Cut) :
    Halo (s.sp a b A z) (s.sp c d A z) := by
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (A.dense z)
  refine ⟨_,_,(s.continuous_sp a b A).continuousAt.tendsto.comp lim,
    (s.continuous_sp c d A).continuousAt.tendsto.comp lim, fun i => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, s.sp_of_sat a b (hu i), s.sp_of_sat c d (hu i)]
  exact PlainPair.range _

end Halo

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Reducing slot connectors to a common broad tape
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}
variable {X Y Z : Box L} {p : Nat.Primes} {w v a b c d : ℝ}

namespace Fit

variable (H : Fit T)

def traceTo (p X a b) (wv : w ≤ v) :=
  (H.radR_iso (spare_ne p) X wv a b).iso.inv ≫ₐ T.evR p X v a b

lemma trace_eq (p X a b) (wv : w ≤ v) :
    T.radSR p (spare p) X w v a b ≫ₐ H.traceTo p X a b wv = T.evR p X v a b := by
  let e := (H.radR_iso (spare_ne p) X wv a b).iso
  change e.hom ≫ₐ e.inv ≫ₐ _ = _
  rw [← Mor.seq_assoc, e.hom_inv, Mor.aid_seq]

lemma trace_monic (p a b) (wv : w ≤ v) (lt : X.mass < v) : (H.traceTo p X a b wv).Monic := by
  unfold traceTo
  apply Mor.Monic.seq (IsoA.inv_monic _)
  rcases H.cases with h|h
  · exact h.evR_monic p lt a b
  · exact ((h.slotR ..).isoOf (h.tapeR ..) _).monic

lemma trace_slide (p X a b c d) (wv : w ≤ v) :
    H.traceTo p X a b wv ≫ₐ (P.place p).slide a b c d _ =
    (P.place p).slide a b c d _ ≫ₐ H.traceTo p X c d wv := by
  apply (H.radR_iso (spare_ne p) X wv a b).epic.cancel.mp
  rw [← Mor.seq_assoc, trace_eq, ← Mor.seq_assoc]
  rw [(P.place p).slide_nat a b c d (T.radS _ X w v), Mor.seq_assoc,
    H.trace_eq]
  exact (P.place p).slide_nat ..

lemma trace_push (wv : w ≤ v) (p X) {x y} (h : Halo x y) :
    Halo ((H.traceTo p X a b wv).push x) ((H.traceTo p X c d wv).push y) := by
  rw [← (H.radR_iso (spare_ne p) X wv a b).epic.push_pull x, ← Mor.seq_push, trace_eq]
  rw [← (H.radR_iso (spare_ne p) X wv c d).epic.push_pull y, ← Mor.seq_push, trace_eq]
  exact (h.pull _).push _

lemma trace_pull (wv : w ≤ v) (p X) {x y} (h : Halo x y) :
    Halo ((H.traceTo p X a b wv).pull x) ((H.traceTo p X c d wv).pull y) := by
  rw [← (H.radR_iso (spare_ne p) X wv a b).epic.push_pull ((H.traceTo p X _ _ wv).pull x),
    ← Mor.seq_pull, trace_eq]
  rw [← (H.radR_iso (spare_ne p) X wv c d).epic.push_pull ((H.traceTo p X _ _ wv).pull y),
    ← Mor.seq_pull, trace_eq]
  exact (h.pull _).push _

abbrev slot (T : ETape P L) (p X w a b) := P.reduce p a b (T.S X w).obj

def Link (f : Mor (slot T p X w a b) (slot T p Y w a b)) : Prop :=
  ∀ ⦃v⦄ (wv : w ≤ v), 0 ≤ v → f ≫ₐ H.traceTo p Y a b wv = H.traceTo p X a b wv

lemma link_res (p) (le : X ≤ Y) (w a b) : H.Link (T.resR p Y X w a b) := by
  intro v wv hv
  rcases H.cases with h|h
  · apply (H.radR_iso (spare_ne p) X wv a b).epic.cancel.mp
    rw [trace_eq, ← Mor.seq_assoc, ←h.res_radSR _ _ le wv, Mor.seq_assoc,
      trace_eq, h.res_evR p le hv]
  · exact (h.slotR ..).onlyFrom

lemma link_cross {k} (co : Cross p k Y X a b) (w) : H.Link (T.cross p Y X w a b) := by
  intro v wv hv
  rcases H.cases with h|h
  · apply (H.radR_iso (spare_ne p) X wv a b).epic.cancel.mp
    rw [trace_eq, ← Mor.seq_assoc, ←H.cross_radS _ co wv, Mor.seq_assoc, trace_eq]
    exact h.cross_ev co hv
  · exact (h.slotR ..).onlyFrom

private lemma room (w z : ℝ) : ∃ v, w ≤ v ∧ 0 ≤ v ∧ z < v :=
  ⟨max (max w 0) (z+1), le_sup_of_le_left le_sup_left, le_sup_of_le_left le_sup_right,
    lt_of_lt_of_le (lt_add_one _) le_sup_right⟩

namespace Link

variable {H}
variable {f f' : Mor (slot T p X w a b) (slot T p Y w a b)}
variable {g : Mor (slot T p X w c d) (slot T p Y w c d)}
variable (h : H.Link f) (k : H.Link g)
include h

lemma monic : f.Monic := by
  obtain ⟨v,wv,hv,lt⟩ := room w X.mass
  apply Mor.Monic.of_seq (g := H.traceTo p Y a b wv)
  rw [h wv hv]
  exact H.trace_monic _ _ _ wv lt

lemma eq (k : H.Link f') : f = f' := by
  obtain ⟨v,wv,hv,lt⟩ := room w Y.mass
  apply (H.trace_monic p a b wv lt).cancel.mp
  rw [h wv hv, k wv hv]

lemma seq {u : Mor (slot T p Y w a b) (slot T p Z w a b)} (k : H.Link u) :
    H.Link (f ≫ₐ u) := by
  intro v wv hv
  rw [Mor.seq_assoc, k wv hv, h wv hv]

include k

lemma slide : f ≫ₐ (P.place p).slide a b c d _ = (P.place p).slide a b c d _ ≫ₐ g := by
  obtain ⟨v,wv,hv,lt⟩ := room w Y.mass
  apply (H.trace_monic p c d wv lt).cancel.mp
  rw [Mor.seq_assoc, ←trace_slide, ←Mor.seq_assoc, h wv hv, trace_slide,
    Mor.seq_assoc, k wv hv]

lemma halo_push {x y} (s : Halo x y) : Halo (f.push x) (g.push y) := by
  obtain ⟨v,wv,hv,lt⟩ := room w Y.mass
  rw [←(H.trace_monic p a b wv lt).pull_push (f.push x),
    ←(H.trace_monic p c d wv lt).pull_push (g.push y)]
  rw [←Mor.seq_push, h wv hv, ←Mor.seq_push, k wv hv]
  exact H.trace_pull _ _ _ (H.trace_push _ _ _ s)

lemma halo_range : Halo f.range g.range := by
  rw [←Mor.push_top, ←Mor.push_top]
  exact h.halo_push k Halo.top

lemma halo_pull {x y} (s : Halo x y) : Halo (f.pull x) (g.pull y) := by
  obtain ⟨v,wv,hv,lt⟩ := room w Y.mass
  rw [←(H.trace_monic p a b wv lt).pull_push x,
    ←(H.trace_monic p c d wv lt).pull_push y]
  rw [←Mor.seq_pull, h wv hv, ←Mor.seq_pull, k wv hv]
  exact H.trace_pull _ _ _ (H.trace_push _ _ _ s)

end Link

end Fit

lemma Cross.rewindow {k} (h : Cross p k X Y a b) (e : d - c = b - a) : Cross p k X Y c d :=
  ⟨h.band,h.age,by linarith only [h.le,e],e ▸ h.bound⟩

lemma Ink.For.cross_zero {t : Terrain} {p : t.good}
    {i : Ink t T p} {x : Glyph t T} (h : i.For .full x) (j)
    {A B : t.Frame L} (co : Cross p (-j) A.val B.val a b) (w) :
    (T.cross p A B w a b).pull (P.sp p a b _ (x A w)) = i j B w a b := by
  rw [← h.cross j (B := A) trivial trivial co, add_neg_cancel, h.zero trivial co.le]

lemma Ink.For.halo {t : Terrain} {p : t.good} [Arith.IsDense R] [(P.spec p).Good]
    {i : Ink t T p} {x : Glyph t T} (h : i.For .full x)
    (H : Fit T) (j B w) (ab : a ≤ b) (e : d - c = b - a) :
    Halo (i j B w a b) (i j B w c d) := by
  obtain ⟨A,co⟩ := frame_cross p (-j) B ab
  have co' := Cross.rewindow co e
  rw [← h.cross_zero j co, ← h.cross_zero j co']
  exact (H.link_cross co w).halo_pull (H.link_cross co' w) (Halo.sp ..)

end OAI.NumberTheory.Langlands.GaloisReciprocity
