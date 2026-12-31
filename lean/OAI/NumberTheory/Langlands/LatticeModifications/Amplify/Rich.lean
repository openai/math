module

public import OAI.NumberTheory.Langlands.LatticeModifications.Amplify.Root
public import OAI.NumberTheory.Langlands.AG.PerfectAmpleAPI.PerfectDescent
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.ClosedMap
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-! # Extension on an ample component

Start with an ample line on a projective scheme. Reduced closed
subspaces after perfection become perfections of reduced closed
subspaces. Thus `extends_perfection` gives richness on the perfection.
This is useful here because by charted geometry an ample component
admits such a model, with high p-powers of the given line coming
from ample lines on the model.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Amplify

open AG Space QC Filter

variable {k : Type} [Field k] {X Y : Space k}

@[expose] public def Rich (L : Line X) : Prop :=
  ∀ ⦃Y : Space k⦄ ⦃f : Y ⟶ X⦄, ClosedImm f → Reduced Y → Extends f L

public lemma Rich.cls {L M : Line X} (h : Rich L) (e : L.cls = M.cls) : Rich M :=
  fun _ _ hf hy => (h hf hy).cls e

lemma Rich.pull {L : Line X} (h : Rich L) {f : Y ⟶ X} (hf : ClosedImm f) : Rich (L.pull f) :=
  fun _ _ hg hz => (h (hg.comp hf) hz).of_comp

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  [AffineLimitLaw] [TargetLocal (k := k) Affine]
  [HigherAPI] [SerreAPI] [AmpleAPI]

lemma rich [FTSep X] (hp : Proper (toPt X)) {L : Line X} (ha : Ample L) :
    Rich (L.pull (perfection.proj p X)) := by
  intro Y f hf hy
  let S := Set.range (ptMap f)
  let T := ptMap (perfection.proj p X) '' S
  have top := (PerfectEquiv.proj p X).isHomeomorph
  have ht : IsClosed T := top.isClosedMap S hf.pt.isClosed_range
  let i := (X.red T).ι
  have hi : ClosedImm i := closedImm_red ht
  have := hi.ftSep
  have ei : Set.range (ptMap (i.perfection p)) = S := by
    apply top.injective.image_injective
    rw [← Set.range_comp, ← ptMap_comp', Space.Hom.perfection_proj, ptMap_comp',
      Set.range_comp, Set.range_eq_univ.mpr (PerfectEquiv.proj p _).isHomeomorph.surjective,
      Set.image_univ]
    exact range_red T
  obtain ⟨u, eu, hu⟩ := hf.redIso hy S rfl
  obtain ⟨v, ev, hv⟩ := (hi.perfection p).redIso (PerfectLocal.reduced p) S ei
  rw [show f = (inv u ≫ v) ≫ i.perfection p by rw [Category.assoc, ev, ← eu]; simp]
  exact (extends_perfection p hp hi ha).comp (.iso _ _)

variable [PerfectAmpleAPI]

lemma high [FTSep X] (hp : Proper (toPt X)) {L : Line (X.perfection p)} (ha : Ample L) :
    ∀ᶠ n : ℕ in atTop, Rich (L.pow (p ^ n)) := by
  obtain ⟨m, M, e⟩ := PerfectAmpleAPI.power p L
  filter_upwards [eventually_ge_atTop m] with n hn
  let N := M.pow (p ^ (n - m))
  have eq : Pic.pull (perfection.proj p X) N.cls = (L.pow (p ^ n)).cls := by
    unfold N
    rw [Line.cls_pow, map_zsmul, Pic.pull_cls, e, Line.cls_pow, Line.cls_pow, ← mul_smul,
      ← pow_add, Nat.sub_add_cancel hn]
  rw [Pic.pull_cls] at eq
  obtain ⟨i⟩ := (Line.cls_eq_iff _ _).mp eq.symm
  have pos : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN := (PerfectAmpleAPI.ample p N).mp ((ha.pow (pow_pos pos n)).of_iso i)
  exact (rich p hp hN).cls eq

public lemma rich_eventually [ChartedAPI k] (hc : Charted X)
    (hu : UniversallyClosed (toPt X)) {L : Line X} (ha : Ample L) :
    ∀ᶠ n : ℕ in atTop, Rich (L.pow (p ^ n)) := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := (hc.perfectQP ha).exists_model p
  -- Properness as in ../../AG/GD/PositiveProof
  have hp : Proper (toPt Y) := by
    refine ⟨FTSep.finiteType _, QcSepScheme.sep _, ?_⟩
    apply UniversallyClosed.of_surjective (f := e.hom ≫ perfection.proj p Y)
    · rwa [Subsingleton.elim ((e.hom ≫ perfection.proj p Y) ≫ toPt Y) (toPt X)]
    · intro y
      obtain ⟨z, rfl⟩ := (PerfectEquiv.proj p Y).isHomeomorph.surjective y
      exact ⟨ptMap e.inv z, by rw [← ptMap_comp]; simp⟩
  filter_upwards [high p hp (ha.pull_affine (.of_isIso e.inv))] with n hn
  refine (hn.pull (.of_isIso e.hom)).cls ?_
  rw [← Pic.pull_cls, Line.cls_pow, map_zsmul, ← Pic.pull_cls, ← Pic.pull_comp, e.hom_inv_id,
    Pic.pull_id, Line.cls_pow]

end OAI.NumberTheory.Langlands.LatticeModifications.Amplify
