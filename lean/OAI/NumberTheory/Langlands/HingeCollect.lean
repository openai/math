module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Whir

/-! Summing wing numbers along fibres. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.RatFin
open Space _root_.CategoryTheory

variable {k : Type} [Field k] {X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma sum_comp {M : Type*} [AddCommMonoid M]
    (hf : RatFin f) (hg : RatFin g) (z : Z (baseAlg k)) (w : X (baseAlg k) → M) :
    ∑ᶠ x : Rf (f ≫ g) z, w x = ∑ᶠ y : Rf g z, ∑ᶠ x : Rf f y, w x := by
  classical
  have : ∀ y, Finite (Rf f y) := hf
  have := hg z
  let := Fintype.ofFinite (Rf g z)
  let : ∀ y, Fintype (Rf f y) := fun _ => Fintype.ofFinite _
  rw [← finsum_comp_equiv (compEquiv f g z).symm]
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl

end OAI.NumberTheory.Langlands.AG.RatFin

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory MeasureTheory

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {l : ℕ} [NeZero l] {X Y Z : Space R.k}

namespace Shape

def gather (S : Shape R) (f : X ⟶ S.atlas l) (g : X ⟶ Y)
    (z : ECy X (S.overhead l)) (y : Y (baseAlg R.k)) : ℚ :=
  ∑ᶠ x : Rf g y, S.wingNumber f z x

variable {f : X ⟶ S.atlas l} {g : X ⟶ Y}
lemma gather_mono (hg : Mono g)
    (z : ECy X (S.overhead l)) (x : X (baseAlg R.k)) :
    S.gather f g z (g.app x) = S.wingNumber f z x :=
  finsum_eq_single _ (⟨x,rfl⟩ : Rf g (g.app x)) fun y h =>
    False.elim (h (Subtype.ext ((Space.mono_iff_injective _).mp hg _ y.prop)))

lemma gather_miss {y} (h : y ∉ Set.range g.app)
    (z : ECy X (S.overhead l)) : S.gather f g z y = 0 := by
  have : IsEmpty (Rf g y) := ⟨fun x => h ⟨_,x.prop⟩⟩
  rw [gather, show (fun x : Rf g y => S.wingNumber f z x) = (fun _ => 0)
    from funext fun x => isEmptyElim x]
  simp

namespace Whir
variable [S.WhirAPI]

def collected (w : S.Whir f) (g : X ⟶ Y) (y : Y (baseAlg R.k)) :
    ECy X (S.overhead l) →ₗ[ℚ] ℚ :=
  ∑ᶠ x : Rf g y, w.linear x

lemma collected_apply (w : S.Whir f) (hg : RatFin g) (y) (z) :
    w.collected g y z = S.gather f g z y := by
  have := hg y
  let := Fintype.ofFinite (Rf g y)
  simp [collected,gather,finsum_eq_sum_of_fintype,LinearMap.sum_apply,linear_apply]

lemma gather_push [ChartDimAPI R.k] (w : S.Whir f) (hg : RatFin g)
    {u : Z ⟶ X} (hu : PQPProper u) (h : S.Whir (u ≫ f)) (z) (y) :
    S.gather f g (ECy.push u z) y = S.gather (u ≫ f) (u ≫ g) z y := by
  rw [gather,gather,RatFin.sum_comp (RatFin.of_comp h.fin) hg]
  exact finsum_congr fun _ => (S.whirLaw l).push w hu h z _

lemma gather_base {T : Space R.k} (w : S.Whir f)
    {u : Z ⟶ X} {g' : Z ⟶ T} {b : T ⟶ Y}
    (s : IsPullback u g' g b) (hz : Charted Z) (hu : MiniEtale u)
    (z) (y') :
    S.gather (u ≫ f) g' (ECy.pull u z) y' = S.gather f g z (b.app y') := by
  rw [gather,gather,← finsum_comp_equiv (RatFin.baseEquiv s y')]
  exact finsum_congr fun x => (S.whirLaw l).pull w hz hu z x

end Whir
end Shape

variable {O : Layer S} [NeZero O.level] {D : Setting R}
    (r : Reading D O) (b : Badge S (baseAlg R.k)) {g : X ⟶ O.sp}
namespace Reading

lemma sample (z) (d) :
    r.wingSample b g z d = ↑(S.gather (g ≫ O.spBase) g z (r.lands b d)) := rfl

variable [S.WhirAPI] [ChartDimAPI R.k]
lemma sample_push (w : S.Whir (g ≫ O.spBase))
    {u : Z ⟶ X} (hu : PQPProper u) (h : S.Whir ((u ≫ g) ≫ O.spBase)) (z) :
    r.wingSample b g (ECy.push u z) = r.wingSample b (u ≫ g) z := by
  rw [Category.assoc] at h
  ext
  rw [sample,sample,w.gather_push (RatFin.of_comp w.fin) hu h,Category.assoc]

def sampleLin (w : S.Whir (g ≫ O.spBase)) :
    ECy X (S.overhead O.level) →ₗ[ℚ] LocallyConstant D.Stone ℝ where
  toFun := r.wingSample b g
  map_add' := by
    intros
    ext d
    simp only [LocallyConstant.add_apply,sample,
      ← w.collected_apply (RatFin.of_comp w.fin),map_add,Rat.cast_add]
  map_smul' := by
    intros
    ext d
    simp only [LocallyConstant.smul_apply,sample,
      ← w.collected_apply (RatFin.of_comp w.fin),map_smul,smul_eq_mul,Rat.cast_mul,
      RingHom.id_apply,Rat.smul_def]

end Reading
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
