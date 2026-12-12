module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Evaluation
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Lens
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Focus
import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Align
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-!
# de Rham forms over the ground field

For `K` an intermediate field contained in qbar. Restriction of
`localMT K` (i.e. extension of de Rham scalars to qbar) is fully
faithful, essentially surjective onto `Systems`. This corroborates
it as a model for mixed Tate motives with de Rham over the ground
field: effective render uses actual frames, then we use the usual
extension by Tate inversion.

The key step is alignment: the TMatrix model works simultaneously
over K and after extending the coefficients.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Groups RSys Pred MumfordTate

variable (K : IntermediateField ℚ ℂ)
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

abbrev wide {K} (X : RSys K HT n) : HSys n := X.restrict qbar id

structure GoodForm : Prop where
  sends {n : Type} [DecidableEq n] [Fintype n] {X : RSys K HT n} :
    localMT K X → Systems (algebraMap K ℂ) (wide X)
  ff {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : RSys K HT n} {Y : RSys K HT m} :
    localMT K X → localMT K Y → ∀ f, X.IsHom Y f ↔ (wide X).IsHom (wide Y) f
  ess {n : Type} [DecidableEq n] [Fintype n] {X : HSys n} :
    Systems (algebraMap K ℂ) X → ∃ (i : FI) (Y : RSys K HT i), localMT K Y ∧ (wide Y).Isomorphic X

def FormTheorem : Prop := ∀ K, K ≤ qbar → GoodForm K

namespace Forms

abbrev s := algebraMap K ℂ

abbrev tall (A : TMatrix n) : RSys K HT n := A.toSys.restrict K id

def Tall : Pred K HT :=
  fun {_} _ _ X => ∃ (i : FI) (A : TMatrix i), (tall K A).Isomorphic X

variable {K} (le : K ≤ qbar) {X : RSys K HT n} {Y : RSys K HT m}

lemma closed : (Systems (s K)).TensorClosed := (_ : Pred qbar HT).tensorClosed_generate

lemma tall_is (A : TMatrix n) : Tall K (tall K A) := ⟨.of _, A, .refl _⟩

include le

lemma sends (x : localMT K X) : Systems (s K) (wide X) := by
  refine x.restrict le id ?_
  rintro _ _ _ _ ⟨M, m, r, rfl⟩
  exact .of ⟨M, m, r, rfl⟩

lemma lift (x : Tall K X) (y : Tall K Y)
    {f} (h : (wide X).IsHom (wide Y) f) :
    X.IsHom Y f := by
  obtain ⟨_, A, g, hg, ug⟩ := x
  obtain ⟨_, B, d⟩ := y
  obtain ⟨j, hj, uj⟩ := d.symm
  apply hg.cancel_right ug.2
  apply hj.cancel_left uj.1
  have m : A.toSys.IsHom B.toSys (j*(f*g)) :=
    (hj.restrict le id).comp (h.comp (hg.restrict le id))
  exact ⟨m.rat, fun σ _ => TMatrix.rat_dR_of_isHom m σ (.rat σ), m.comm⟩

omit le

variable [Algebra.IsAlgebraic ℚ K] [Ensemble] [ChangeLaw]

lemma cover {Z : HSys n} (z : Systems (s K) Z) :
    ∃ (i : FI) (A : TMatrix i), A.toSys.Isomorphic Z := by
  obtain ⟨i, A, e⟩ := (success _).frames z
  exact ⟨i, A, e.symm⟩

include le

lemma tall_closed : ((localMT K) ⊓ (Tall K)).TensorClosed := by
  have c := closed_localMT K
  refine .of_mono ⟨c.unit, ?_⟩ ?_ ?_ ?_ ?_
  · refine ⟨.of Unit, TMatrix.tate 0, ?_⟩
    rw [tall, TMatrix.tate_toSys, linePow_zero]
    exact .refl _
  · rintro _ _ _ _ _ _ _ _ ⟨x, _, A, a⟩ ⟨y, _, B, b⟩
    refine ⟨c.sum x y, .of _, A.sum B, ?_⟩
    erw [tall, TMatrix.sum_toSys]
    exact a.sum b
  · rintro _ _ _ _ _ _ _ _ ⟨x, _, A, a⟩ ⟨y, _, B, b⟩
    refine ⟨c.tens x y, .of _, A.tens B, ?_⟩
    rw [tall, TMatrix.tens_toSys]
    exact a.tens b
  · rintro _ _ _ _ ⟨x, i, A, a⟩
    refine ⟨c.dual x, i, A.dual, ?_⟩
    rw [tall, TMatrix.dual_toSys]
    exact a.dual
  · rintro _ _ _ _ _ _ _ _ f ⟨y, b⟩ h m
    have x := c.mono y h m
    obtain ⟨i, A, g, e, u⟩ := cover (sends le x)
    exact ⟨x, i, A, g, h.cancel_left m (lift le (tall_is A) b ((h.restrict le id).comp e)), u⟩

omit le

omit [Algebra.IsAlgebraic ℚ K] [Ensemble] [ChangeLaw] in
lemma folio_iso {A B : Folio K} (e : A ≅ B) :
    ((A.sys (s K)).restrict K id).Isomorphic ((B.sys (s K)).restrict K id) :=
  have m := e.hom.ok.mor (s K)
  ⟨_, ⟨m.rat, fun _ h => e.hom.ok.compat h, m.comm⟩, Folio.bij e.hom _⟩

lemma gen_tall : localGen K ≤ Tall K := by
  rintro _ _ _ _ ⟨M, m, r, rfl⟩
  obtain ⟨A, ⟨e⟩⟩ := (perform (s K)).aligned (success _).basic (DAgm.isMT_iff.mp m)
  refine ⟨A.n, A.tm (s K), (folio_iso e).trans ?_⟩
  let d : M.stripped ≅ M.stripped := .refl _
  exact Isomorphic.dual (Isomorphic.symm ⟨_,
    (archRule_natural K).pull (fun x => x.property) d.hom r (Arch.frames 0 M (s K)),
    (LinearMap.bijective_toMatrixOver_mulVec ..).mpr (Cell.pullBIso (Sp.pt _) ℚ 0 d).bijective⟩)

include le

lemma tall_of_local : localMT K ≤ Tall K :=
  le_trans (Pred.generate_le (le_inf (le_generate _) gen_tall) (tall_closed le)) inf_le_right

omit le

def Image (K : IntermediateField ℚ ℂ) : Pred qbar HT :=
  fun {_} _ _ Z => ∃ (i : FI) (Y : RSys K HT i), localMT K Y ∧ (wide Y).Isomorphic Z

include le

lemma image_closed : (Image K).TensorClosed := by
  have c := closed_localMT K
  refine .of_mono ⟨.of _, _, c.unit, .refl _⟩ ?_ ?_ ?_ ?_
  · rintro _ _ _ _ _ _ _ _ ⟨_, _, x, a⟩ ⟨_, _, y, b⟩
    exact ⟨.of _, _, c.sum x y, a.sum b⟩
  · rintro _ _ _ _ _ _ _ _ ⟨_, _, x, a⟩ ⟨_, _, y, b⟩
    exact ⟨.of _, _, c.tens x y, a.tens b⟩
  · rintro _ _ _ _ ⟨i, _, x, a⟩
    exact ⟨i, _, c.dual x, a.dual⟩
  · rintro _ _ _ _ _ _ Z _ f ⟨_, _, y, b⟩ h m
    obtain ⟨i, A, a⟩ := cover (closed.mono (closed.iso (sends le y) b) h m)
    refine ⟨i, tall K A, ?_, a⟩
    obtain ⟨g, d, u⟩ := a
    obtain ⟨j, k, v⟩ := b.symm
    exact c.mono y (lift le (tall_is A) (Pred.apply_le (tall_of_local le) y)
      (k.comp (h.comp d))) (minj_mul v.1 (minj_mul m u.1))

lemma ess : Systems (s K) ≤ Image K := by
  refine Pred.generate_le ?_ (image_closed le)
  rintro _ _ _ _ ⟨M, m, r, rfl⟩
  exact ⟨.of _, _, .of ⟨M, m, r, rfl⟩, .refl _⟩

lemma of_system {A : TMatrix n} (h : Systems (s K) A.toSys) :
    localMT K (tall K A) := by
  obtain ⟨_, _, x, f, a, u⟩ := Pred.apply_le (ess le) h
  exact (closed_localMT K).iso x
    ⟨f, lift le (Pred.apply_le (tall_of_local le) x) (tall_is A) a, u⟩

lemma good : GoodForm K where
  sends := sends le
  ff x y _ := ⟨(·.restrict le id), lift le (Pred.apply_le (tall_of_local le) x)
    (Pred.apply_le (tall_of_local le) y)⟩
  ess := Pred.apply_le (ess le)
end Forms

lemma isAlg (le : K ≤ qbar) : Algebra.IsAlgebraic ℚ K :=
  Algebra.IsAlgebraic.of_injective (IntermediateField.inclusion le) (IntermediateField.inclusion le).injective

theorem FormTheorem.assemblyStep [Ensemble] [ChangeLaw] : FormTheorem :=
  fun K le => have := isAlg K le; Forms.good le

end OAI.NumberTheory.Transcendence.MixedTate.MT
