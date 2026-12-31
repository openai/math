module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Supplement
public import OAI.NumberTheory.Langlands.ComparisonAPI
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.TateRamification
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.WDCommon

/-!
# Proof of field-of-traces statements
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

namespace Exact

open Langlands

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {a : TraceMember F} {t : ℤ} {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

section
variable {p : ℕ} [Fact p.Prime]

private lemma shift {X : FRep (QpBar p) (AbsGal F)}
    {w : ℤ} {v : FinPlace F} (hv : X.Good v) (hw : X.WeightAt v w) (t : ℤ) :
    (X.tate (-t)).Good v ∧ (X.tate (-t)).WeightAt v (w - 2 * t) := by
  refine ⟨hv.tate _, fun x hx => ?_⟩
  rw [aFrobRoots_tate _ _ hv.1] at hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  have e : ((↑(w - 2 * t) : ℝ) / 2) = ((-t : ℤ) : ℝ) + (w : ℝ) / 2 := by push_cast; ring
  have pos : 0 < (v.q : ℝ) := by exact_mod_cast lt_trans zero_lt_one v.one_lt_q
  rw [e, Real.rpow_add pos, Real.rpow_intCast]
  exact ((hasAllNorm_natCast _).zpow _).mul (hw y hy)

end

variable [PeriodRings] [LocalWDData] [GeoAPI]

private noncomputable def shifted (b : TraceMember F) (t : ℤ) : TraceMember F :=
  { b with X := b.X.tate t, ok := b.ok.tate t }

private lemma unshifted (R : ReductionToEffective)
    (h : (a.X.tate t).ArithmeticBound a.ι E β) (b : TraceMember F) (ht : AgreeAfter t a b) :
    Unshifted b t E β := by
  have d := (R.effective (shifted a t) E β h).2 (shifted b t) ht
  refine ⟨(geometric_tate_iff t).mp d.geometric, h.transfer ht, fun w => (d.ht w).1.tate _,
    fun w v hv => ?_⟩
  have hg := d.good v (hv.tate t) w
  exact shift hg (d.weight w v hg) _

variable [ExactComparison]

private lemma shared {X : (b : TraceMember F) → FRep (QpBar b.p) (AbsGal F)}
    (g : ∀ b, AgreeAfter t a b → (X b).Geometric)
    (ok : ∀ b, (X b).TraceOK)
    (self : AgreeAfter t a a)
    (same : ∀ b, AgreeAfter t a b → (X a).SameTrace a.ι (X b) b.ι)
    (field : (X a).TraceField a.ι E)
    (f : ClosureHom F K) (v : FinPlace K) :
    ∃ M : WD (AlgClosure ℚ) (LocalWeil v.Comp), M.Rational E ∧
      ∀ b, AgreeAfter t a b → (M.map b.ι).Iso (((X b).galRes f).wd v) := by
  have ga := (g _ self).galRes f
  have sa := ((ok a).galRes f).semisimple
  obtain ⟨M, ma, hm⟩ := ExactComparison.rational ga sa
    (field.galRes f (ok a).finitelyRamified) v
  refine ⟨M, hm, fun b hb => ?_⟩
  have i := ExactComparison.compare ga sa ((g b hb).galRes f) ((ok b).galRes f).semisimple
    ((same b hb).galRes f (ok a).finitelyRamified (ok b).finitelyRamified) v
  exact i.transport ma

theorem supplement [WeightTheorem] (R : ReductionToEffective) : ModelSupplement where
  packet _ g _ _ _ f _ l :=
    ((g.galRes f).prod (geometric_tateLine _)).tensorGenerated l
  given a g E hE := by
    obtain ⟨D, le, fd, c⟩ := R.uniform a g E hE
    refine ⟨D, le, fd, ?_⟩
    intro b t K _ _ f n traces V l v
    obtain ⟨gv, sv, -⟩ := c.label t f l
    obtain ⟨M, m, -⟩ := c.model_label t f l v
    refine ⟨ExactComparison.rational gv sv ?_ v, M, m⟩
    have l' : ((b.X.tate n).galRes f).withTate.TensorGenerated V := by
      rw [galRes_tate]
      exact ((tate_withTate ..).prod (withTate_line ..)).trans l
    have ram := ((b.ok.tate n).galRes f).finitelyRamified
    exact ram.eventually_good.degreeOne.mono (traces l')
  untwist a t E β h := by
    have sa := a.ok.tate t
    have self : AgreeAfter t a a := h.traceField.sameTrace
    have d := unshifted R h
    refine ⟨self, d, ?_⟩
    intro K _ _ f v
    refine ⟨shared (fun b hb => (d b hb).geometric) (fun b => b.ok) self
      (fun _ h => (sameTrace_tate_iff t).mp h) ((traceField_tate_iff t).mp h.traceField) f v,
      fun w => ?_⟩
    refine shared (fun b hb => (d b hb).block w) ?_ self ?_ ?_ f v
    · exact fun b => ((b.ok.tate t).of_embeds (embeds_sub ..)).tate _
    · exact fun b t' => (WeightTheorem.blocks sa h (b.ok.tate t) t' w).tate _
    · exact ((WeightTheorem.weighted sa h).bound w).arithmeticBound.traceField.tate _

end Exact
end OAI.NumberTheory.Langlands.WeightMonodromy
