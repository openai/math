module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GradeEstimates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Plate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SectionLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-!
# A rank-limit recipe computing grade jets in scope

One and the same list of instructions computes for every profile pair.
Thus comparisons not necessarily over the ambient category also respect grade jets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

open Filter Topology

section

variable {C : Ac} [Tensor C] {R S : Arith}
    (F : TFun C R.B) (F' : TFun C S.B) {X Z N : C}

/-- Compute via the section encoded by `f`, evaluation and the composite
of grade inclusion with widening. -/
def extractGrade (f : Mor Z (X ⊗ₒ N)) (A B : R.Bundle)
    (e : Mor (F.bundle N).obj B.obj) (r : Mor A.obj B.obj) :
    ((F.bundle X).tensor A).Cut :=
  ((F.bundle X).gen ◁ₐ A.map B r).pull
    (((F.bundle X).gen ◁ₐ (F.bundle N).map B e).push
      (((F.bundle Z).map ((F.bundle X).tensor (F.bundle N))
        (R.obj.map (F.map f) ≫ₐ R.obj.map (F.mul X N).inv)).range))

variable {F F'}

theorem extractGrade_cut (m : BasedTMap F F')
    (f : Mor Z (X ⊗ₒ N)) {A B : R.Bundle} {A' B' : S.Bundle}
    {x : m.Plate A A'} {y : m.Plate B B'} {e r e' r'}
    (he : (m.frame N).Arrow y e e') (hr : x.Arrow y r r') :
    ((m.frame X).tensor x).cut (extractGrade F f A B e r) =
      extractGrade F' f A' B' e' r' := by
  have hi := TMap.Plate.Arrow.inv (e := R.obj.iso (F.mul X N))
    (e' := S.obj.iso (F'.mul X N)) (m.frame_mul X N)
  unfold extractGrade
  rw [hr.lpull, ← fiberLeft (F.bundle X) (F.bundle N),
    ((m.frame X).id.tensor he).push, fiberLeft]
  congr 2
  exact ((m.frame_arrow f).seq hi).range

end

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

theorem WireClass.arrow_clear {W : WireClass R} (X : W.N) {p}
    (hc : (W.ofN X).Clear p) :
    ∃ (Z : W.N) (f : Mor Z X),
      ((W.ofN Z).map (W.ofN X) (R.obj.map (W.incl.map f))).range = p := by
  obtain ⟨u,e⟩ := (R.exists_sub_nGen_iff (W.toN X) p).2 hc
  have h := W.sub (W.ok_ofN X) (R.neutral_ofN u.obj)
    (f := R.nObj.map u.incl) (R.exact_nObj.map_monic u.incl_monic)
  exact ⟨h.inN,u.incl,e⟩

/-- One step to compute the grade in any stage. -/
structure GradeRecipe (t : Tape P L) (w : ℝ) {W : WireClass R} (X : W.N) where
  p : Nat.Primes
  u : ℝ
  used : p ∈ t.uses
  wide : w ≤ u
  nn : 0 ≤ u
  ok : W.OK (t.T u)
  Z : W.N
  f : Mor Z (X ⊗ₒ ok.inN)

variable {w : ℝ} {W : WireClass R} {X : W.N}

def GradeRecipe.ambient (c : GradeRecipe t w X) (a b : Profile G) :
    ((W.ofN X).tensor (l.slots.grade w a b)).Cut :=
  extractGrade W.incl c.f _ (l.slots.slot c.u b) (l.eval c.u b)
    (l.slots.inc w a b ≫ₐ l.slots.rad c.p w c.u b)

namespace SlotEstimates
variable {l s}
variable (h : SlotEstimates l s)
include h

theorem seed_eval {C : R.Bundle} {Y} (hy : s.Code C Y) {k} (hk : SlopeLower C Y k)
    {b} (ok : l.slots.OK w b) (hw : 0 ≤ w) (hb : b.mass < w) (hm : b.mass ≤ w + k) :
    (C.gen ◁ₐ (t.T w).map _ (l.eval w b)).push ((jetSource l).sections s w C Y) =
      l.seedJet s w b C Y := by
  have hp : (Port.tape (L := L)).Broad w b := hb
  apply (h.epic ok hp C).pull_injective
  rw [h.port_pull ok hp hy.core, ← (h.lift hp.fits).image_eq hy hk hw hm]
  erw [Mor.pull_push]
  rw [h.kernel ok hp]
  have e : C.gen ◁ₐ Port.tape.evG t w = aid (C.gen ⊗ₒ (t.T w).gen) := by
    change C.gen ◁ₐ (t.T w).map (t.T w) (aid _) = _
    rw [Bundle.map_aid]
    simp
  unfold baseImage
  erw [e, Mor.aid_push]


variable [R.Coherent] (sec : (jetSource l).SectionLaws s) (hw : W.HasTape t)
include sec hw

private theorem one (w n : ℝ) {Y} (hy : s.Code (W.ofN X) Y)
    {k} (hk : SlopeLower (W.ofN X) Y k) :
    ∃ c : GradeRecipe t w X, ∀ a b : Profile G, l.slots.OK w b → b.mass ≤ n →
      c.ambient l a b = l.gradeJet s w a b (W.ofN X) Y := by
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ : ∃ u : ℝ, w ≤ u ∧ 0 ≤ u ∧ n < u ∧ n ≤ u + k := by
    exact ⟨|w| + |n| + |k| + 1, by grind, by positivity, by grind, by grind⟩
  obtain ⟨p,hp⟩ := h.valid.infinite.nonempty
  obtain ⟨Z,f,e⟩ := WireClass.arrow_clear (X ⊗ₒ (hw h₂).inN)
    (sec.clear_sections h₂ hy.core)
  refine ⟨⟨p,u,hp,h₁,h₂,hw h₂,Z,f⟩, ?_⟩
  intro a b ok m
  change ((W.ofN X).gen ◁ₐ
    (l.slots.grade w a b).map _ (l.slots.inc w a b ≫ₐ l.slots.rad p w u b)).pull
      (((W.ofN X).gen ◁ₐ (t.T u).map _ (l.eval u b)).push
        (((W.ofN Z).map _ (R.obj.map (W.incl.map f) ≫ₐ aid _)).range)) = _
  rw [Mor.seq_aid]
  erw [e, h.seed_eval hy hk (h.valid.mono ok h₁) h₂ (m.trans_lt h₃) (m.trans h₄)]

  rw [Bundle.map_seq _ (l.slots.slot w b), wl_seq, Mor.seq_pull, h.seed_rad ok hy.core hp h₁]
  rfl

theorem stream (w : ℝ) {Y} (hy : s.Core (W.ofN X) Y) :
    ∃ c : ℕ → GradeRecipe t w X, ∀ a b : Profile G, l.slots.OK w b →
      Tendsto (fun n => (c n).ambient l a b) atTop (𝓝 (l.gradeJet s w a b (W.ofN X) Y)) := by
  obtain ⟨Z,tZ,H⟩ := h.dense hy
  choose c hc using fun n : ℕ => h.one sec hw w n (H n).1 (H n).2.2.choose_spec
  refine ⟨c, fun a b ok => ?_⟩
  have hs : Tendsto (fun n => l.seedJet s w b (W.ofN X) (Z n)) atTop
      (𝓝 (l.seedJet s w b (W.ofN X) Y)) := by
    rw [tendsto_iff_dist_tendsto_zero] at tZ ⊢
    apply squeeze_zero (fun n => dist_nonneg)
      (fun n => h.seed_dist_le ok (H n).1.core hy)
    simpa using tZ.const_mul (t.mult * b.mass)
  have hg : Tendsto (fun n => l.gradeJet s w a b (W.ofN X) (Z n)) atTop
      (𝓝 (l.gradeJet s w a b (W.ofN X) Y)) :=
    (Mor.continuous_pull _).continuousAt.tendsto.comp hs
  apply hg.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b.mass)] with n hn
  exact (hc n a b ok hn).symm

end SlotEstimates

end OAI.NumberTheory.Langlands.FundamentalCurve
