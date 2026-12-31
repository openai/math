module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corr
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Quick

/-!
# Finite-mode rapid scores
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


def Band (f : Frame L) (T : Finset (Mode L)) : Prop := ∑ i ∈ T, i.facet f = f

def Trig (f : Frame L) : Prop := ∃ T, Band f T

variable {f g : Frame L} {T U : Finset (Mode L)}

namespace Band

lemma eq (h : Band f T) : ∑ i ∈ T, i.facet f = f := h

lemma trig (h : Band f T) : Trig f := ⟨_,h⟩

lemma out (h : Band f T) {i} (hi : i ∉ T) : i.facet f = 0 := by
  rw [←h, map_sum]
  exact Finset.sum_eq_zero (fun _ hj => Mode.facet_ne _ (ne_of_mem_of_not_mem hj hi).symm _)

lemma mono (h : Band f T) (hT : T ⊆ U) : Band f U :=
  (Finset.sum_subset hT (fun _ _ hi => h.out hi)).symm.trans h

lemma zero : Band (0 : Frame L) T := by simp [Band]

lemma single {i : Mode L} (h : i.facet f = f) : Band f {i} := by simpa [Band]

lemma add (h : Band f T) (k : Band g T) : Band (f+g) T := by
  simp only [Band,map_add,Finset.sum_add_distrib,h.eq,k.eq]

lemma smul (h : Band f T) (c : ℂ) : Band (c • f) T := by
  simp only [Band,map_smul,← Finset.smul_sum,h.eq]

lemma star (h : Band f T) : Band (star f) (T.image Mode.twin) := by
  rw [Band,Finset.sum_image ((show Function.Involutive (Mode.twin (L := L)) from Mode.twin_twin).injective.injOn)]
  simp_rw [Mode.twin_facet,← star_sum,h.eq]

end Band

namespace Trig

lemma zero : Trig (0 : Frame L) := ⟨∅,.zero⟩

lemma single {i : Mode L} (h : i.facet f = f) : Trig f := (Band.single h).trig

lemma add (h : Trig f) (k : Trig g) : Trig (f+g) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ((h.mono Finset.subset_union_left).add (k.mono Finset.subset_union_right)).trig

lemma smul (h : Trig f) (c : ℂ) : Trig (c • f) :=
  h.elim fun _ h => (h.smul _).trig

lemma sum {α : Type*} {f : α → Frame L} {s : Finset α} (h : ∀ i ∈ s, Trig (f i)) :
    Trig (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma star (h : Trig f) : Trig (star f) := h.elim fun _ h => h.star.trig

lemma continuous (h : Trig f) : Continuous f := by
  obtain ⟨T,h⟩ := h
  rw [←h.eq, coe_sum]
  change Continuous (fun a => (∑ i ∈ T, ⇑(i.facet f)) a)
  simp only [Finset.sum_apply]
  exact continuous_finsetSum _ (fun _ _ => Mode.continuous_facet _ _)

end Trig

variable {F G : Score L}

def Banded (F : Score L) (T : Finset (Mode L)) := ∀ x, Band (slice x F) T

namespace Banded

set_option backward.isDefEq.respectTransparency.types false in
lemma iff : Banded F T ↔ ∑ i ∈ T, i.cut F = F := by
  constructor
  · intro h
    apply slice_ext
    simpa only [map_sum,Mode.slice_cut]
  · intro e x
    simpa only [Band,map_sum,Mode.slice_cut] using congrArg (slice x) e

lemma eq (h : Banded F T) : ∑ i ∈ T, i.cut F = F := iff.mp h

lemma hat (h : Banded F T) (t) : Band (hatAt t F) T := by
  simpa only [Band,map_sum,Mode.hat_cut] using congrArg (hatAt t) h.eq

lemma out (h : Banded F T) {p : Spot L} (hp : p.1 ∉ T) : mark p F = 0 :=
  (h.hat _).out hp

lemma mono (h : Banded F T) (ht : T ⊆ U) : Banded F U := fun x => (h x).mono ht

lemma zero : Banded (0 : Score L) T := fun _ => Band.zero

lemma add (h : Banded F T) (k : Banded G T) : Banded (F+G) T :=
  fun x => by rw [map_add]; exact (h x).add (k x)

lemma smul (h : Banded F T) (c : ℂ) : Banded (c • F) T := fun x => by rw [map_smul]; exact (h x).smul c

lemma shift (h : Banded F T) (s) : Banded (shift s F) T := by
  simp only [iff,Mode.cut_shift,←map_sum,h.eq]

lemma mul_right (h : Banded F T) (G) : Banded (F*G) T := by
  simp only [iff,Mode.cut_left,←Finset.sum_mul,h.eq]

lemma mul_left (h : Banded F T) (G) : Banded (G*F) T := by
  simp only [iff,Mode.cut_right,←Finset.mul_sum,h.eq]

end Banded

lemma Band.chord (h : Band f T) (u) : Banded (chord u f) T :=
  fun _ => by rw [chord_slice]; exact h.smul _

structure Fine (F : Score L) : Prop where
  band : ∃ T, Banded F T
  quick : Quick (fun t => ‖hatAt t F‖)

namespace Fine

lemma zero : Fine (0 : Score L) := ⟨⟨∅,.zero⟩,by simpa using Quick.zero⟩

lemma add (h : Fine F) (k : Fine G) : Fine (F+G) where
  band := h.band.elim fun _ hh => k.band.elim fun _ kk =>
    ⟨_, (hh.mono Finset.subset_union_left).add (kk.mono Finset.subset_union_right)⟩
  quick := (h.quick.add k.quick).mono fun t => by rw [map_add]; exact norm_add_le ..

lemma sum {α : Type*} {f : α → Score L} {s : Finset α} (h : ∀ i ∈ s, Fine (f i)) :
    Fine (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma csmul (h : Fine F) (c : ℂ) : Fine (c • F) where
  band := h.band.imp fun _ hh => hh.smul _
  quick := by simpa [norm_smul] using h.quick.mul (norm_nonneg c)

lemma smul (h : Fine F) (c : ℝ) : Fine (c • F) := by
  simpa using h.csmul c

lemma shift (h : Fine F) (s) : Fine (shift s F) where
  band := h.band.imp fun _ hh => hh.shift _
  quick := by simpa [hatAt_shift, norm_smul, Complex.norm_exp] using h.quick

lemma star (h : Fine F) : Fine (star F) where
  band := h.band.elim fun _ hh => ⟨_,fun x => (hh x).star⟩
  quick := by simpa [hatAt_star] using h.quick.flip

lemma mul_left (h : Fine F) (G) : Fine (G*F) where
  band := h.band.imp fun _ hh => hh.mul_left _
  quick := by
    obtain ⟨c,hc⟩ := hatAt_bound G
    refine (h.quick.mul ((norm_nonneg _).trans (hc 0))).mono fun t => ?_
    rw [hatAt_mul]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))

lemma mul_right (h : Fine F) (G) : Fine (F*G) where
  band := h.band.imp fun _ hh => hh.mul_right _
  quick := by
    obtain ⟨c,hc⟩ := hatAt_bound G
    refine (h.quick.mul ((norm_nonneg _).trans (hc 0))).mono fun t => ?_
    rw [hatAt_mul,mul_comm c]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _))

lemma chord (hf : Trig f) {u : Pulse} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Fine (chord u f) where
  band := Exists.imp (fun _ h => h.chord _) hf
  quick := ((Quick.ft hu u.signal.hasCompactSupport).mul (norm_nonneg f)).mono fun t =>
    by rw [chord_hat,norm_smul,mul_comm]

lemma quick_mark (h : Fine F) (i : Mode L) : Quick (fun t => ‖mark (i,t) F‖) :=
  h.quick.mono fun _ => norm_mark_le ..

lemma quick_inner (h : Fine G) (F : Score L) (i : Mode L) :
    Quick (fun t => ‖⟪mark (i,t) F,mark (i,t) G⟫_ℂ‖) := by
  obtain ⟨c,hc⟩ := mark_bound F
  exact ((h.quick_mark i).mul ((norm_nonneg _).trans (hc (i,0)))).mono fun _ =>
    (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))

lemma smooth (h : Fine G) (F : Score L) (i : Mode L) :
    ContDiff ℝ (⊤ : ℕ∞) (tune F (i.cut G)) := by
  apply Quick.smooth _ (tune_continuous ..) (tune_compact ..)
  simpa only [angFT_tune_cut] using h.quick_inner F i

end Fine

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
