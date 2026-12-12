module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.Variables
import OAI.NumberTheory.Transcendence.MumfordTate.K.Crossing
import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
import OAI.NumberTheory.Transcendence.Groups.RSys.TranslationFibers

/-!
# Free polynomial variables above pure

For weighted categories with generic comparison. This yields the
polynomiality theorem (using `FreeAbovePure.polynomiality`).

Proof:
* adjoining an object built by a single extension is polynomial,
  using intersection theorem and the square-zero step;
* now use that all objects are built from pure objects by iterated
  extensions; combine with Zorn to generate the whole category.
-/

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

universe u

variable {K : IntermediateField ℚ ℂ} {I : Type u}
variable {n a b : Type} [DecidableEq n] [Fintype n]
  [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
variable {X : RSys K I n}
variable {h : HT → I}

public lemma PureWeight.semipure {w : ℤ} (hx : X.PureWeight h w) : X.Semipure h := by
  let Z (_ : Unit) := X
  refine ⟨.of Unit, fun _ => .of n, Z, (isHom_blockIn Z ()).isomorphic ?_,
    fun _ => ⟨w, hx⟩⟩
  refine ⟨minj_blockIn .., (surjective_mulVec_iff_rank _).mpr ?_⟩
  rw [(injective_mulVec_iff_rank _).mp (minj_blockIn ..)]
  simp

namespace Pred

variable {p q d : Pred K I}

/-- Adjoining an extension. -/
lemma Intersect.variables_of_extension
    (hint : Intersect X.Principal q) (hx : X.Generic)
    {A : RSys K I a} {B : RSys K I b} (ha : q A) (hb : q B)
    {f g} (hf : A.IsHom X f) (hg : X.IsHom B g)
    (hi : Function.Injective f.mulVec) (hs : Function.Surjective g.mulVec)
    (he : Function.Exact f.mulVec g.mulVec) :
    ∃ s, Variables q (Generate (X.Principal ⊔ q)) s := by
  suffices ∃ s, Variables (X.Principal ⊓ q) X.Principal s by
    obtain ⟨s, hv⟩ := this
    exact ⟨s, hv.pushout hint⟩
  obtain ⟨_, Y, e⟩ := hint.singly (.inl X.singlyGenerated_principal)
  have hy : Y.GeneratedBy X := (apply_le e.ge Y.principal_self).1
  have hay : A.GeneratedBy Y := apply_le e.le ⟨(Subquotient.of_mono hf hi).generatedBy, ha⟩
  have hby : B.GeneratedBy Y := apply_le e.le ⟨(Subquotient.of_epi hg hs).generatedBy, hb⟩
  rw [e]
  apply hy.variables_of_crossing hx hf.range
  intro σ hσ
  have hK := hσ.of_tower K
  have hA := A.jump_eq_one_of_pfld (σ := σ)
    fun z => hσ ⟨_, hay.matrixField_le z.2⟩
  have hB := B.jump_eq_one_of_pfld (σ := σ)
    fun z => hσ ⟨_, hby.matrixField_le z.2⟩
  constructor
  · intro v
    apply (he _).mp
    rw [mulVec_mulVec, Matrix.mul_sub, hg.jump_comm hK, hB]
    simp
  · rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.sub_mul, ← hf.jump_comm hK, hA]
    simp

public theorem Weighted.freeAbovePure [IntersectionTheory.{u}]
    (hp : p.Weighted h) (gen : p.GenericCategory) : FreeAbovePure p h := by
  intro q d hq hd hpq hqd hdp
  apply exists_variables_of_step hq hqd
  intro r hr hqr hrd
  by_contra hn
  apply hrd.not_ge
  intro n _ _ X hx
  have hw := (hp.weights (apply_le hdp hx)).weights
  apply hw.induction r
  · intro w _ A hA hpure
    exact apply_le (hpq.trans hqr) ⟨hd.subquotient hx hA, hpure.semipure⟩
  · intro _ _ _ _ A B C f g hf hg hi hs he _ _ hB ha hc
    have hb := hd.subquotient hx hB
    have hbd := hd.principal_le hb
    have hr' : r ≤ Generate (B.Principal ⊔ r) := le_sup_right.trans (le_generate _)
    suffices Generate (B.Principal ⊔ r) ≤ r from
      apply_le (le_sup_left.trans ((le_generate _).trans this)) B.principal_self
    by_contra hne
    refine hn ⟨_, tensorClosed_generate _, lt_of_le_not_ge hr' hne,
      generate_le (sup_le hbd hrd.le) hd, ?_⟩
    exact (gen.hasIntersection.intersect B.tensorClosed_principal hr
      (hbd.trans hdp) (hrd.le.trans hdp)).variables_of_extension
        (gen.generic (apply_le hdp hb)) ha hc hf hg hi hs he

end Pred
end OAI.NumberTheory.Transcendence.Groups.RSys
