module

public import OAI.NumberTheory.Langlands.LatticeModifications.RelCoord
public import OAI.NumberTheory.Langlands.AG.Lang
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Frobenius-Lang on ordinary Witt jet groups -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.jet
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] (n : ℕ) {E : Type}
    (σ : Equiv.Perm E) (t : ℕ∞)

set_option backward.isDefEq.respectTransparency.types false in
def frob : jet p k n E t ⟶ jet p k n E t where
  app := Gauge.shiftMap σ (JetRing.map (pfrob _ p))
  naturality φ x := by
    simp only [map_def, Gauge.map, ← Gauge.shiftMap_comp_apply, ← JetRing.map_comp]
    rw [show (pfrob _ p).comp φ.hom.toRingHom = φ.hom.toRingHom.comp (pfrob _ p)
      from RingHom.ext fun _ => (map_pow ..).symm]; rfl

lemma digits_frob {A : CommAlgCat.{0} k} (x : jet p k n E t A) (i) :
    digits 0 ((frob p k n σ t).app x) i =
      pfrob _ p (digits 0 x (σ.symm i.1,i.2)) :=
  JetRing.coeff_map ..

lemma frob_hom : Gr.IsHom (frob p k n σ t) :=
  ⟨fun _ _ => map_mul (Gauge.shiftMap ..) _ _⟩

lemma rounds : Gr.Rounds (frob p k n σ t) := by
  intro A B φ _ h x y e
  apply (Space.mono_iff_injective (coord ..)).mp inferInstance A
  refine Prod.ext rfl (funext fun i => ?_)
  change digits _ _ i = digits _ _ i
  rw [digits_frob, digits_frob, ← sub_eq_zero, ← map_sub]
  have E : digits 0 x (σ.symm i.1,i.2) - digits 0 y (σ.symm i.1,i.2) ∈ RingHom.ker φ.hom := by
    rw [RingHom.mem_ker, map_sub]
    change φ _ - φ _ = 0
    rw [← digits_map, ← digits_map, e, sub_self]
  have h' := Ideal.pow_mem_pow E 2
  rw [h, Ideal.mem_bot] at h'
  exact pow_eq_zero_of_le (Fact.out : p.Prime).two_le h'

omit [ZeroCast k p] in
private lemma irr (ι : Type) : PreirreducibleSpace (AffSpace (pt k) ι).Pt := by
  have h := (AffSpace.isPullback_spec (ptIso k).hom ι).flip.isIso_snd_of_isIso
  have : PreirreducibleSpace (Spec (AffSpace.Poly (baseAlg k) ι)).Pt :=
    (ptSpec _).isOpenEmbedding.preirreducibleSpace
  exact (@OpenImm.of_isIso _ _ _ _ _ h).pt.preirreducibleSpace

def lang := Gr.lang (frob p k n σ t)

variable (t : ℕ)

lemma preirr [Finite E] : PreirreducibleSpace (jet p k n E t).Pt := by
  have := irr k (Digits n E 0 t)
  exact (coord_openImm ..).pt.preirreducibleSpace

lemma smooth_pt [Finite E] : Smooth (jet p k n E t).toPt :=
  (coord_openImm ..).etale.smooth.comp (AffSpace.smooth_π ..)

lemma lang_cover [Finite E] [LangAPI k] :
    FiniteMap (lang p k n σ t) ∧ Etale (lang p k n σ t) ∧
      Function.Surjective (ptMap (lang p k n σ t)) := by
  have := preirr p k n (E := E) t
  exact LangAPI.lang _ (isAffine ..) (smooth_pt ..) inferInstance (frob_hom ..) (rounds ..)

end OAI.NumberTheory.Langlands.LatticeModifications.jet
