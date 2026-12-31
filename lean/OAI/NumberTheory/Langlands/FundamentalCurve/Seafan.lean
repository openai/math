module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Serial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.UnaryStage
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.BoardSub
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GroundTop
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Probe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.StageSheaf
import OAI.NumberTheory.Langlands.FundamentalCurve.Constant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! Rove. The isotropy example. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve


variable {ι : Type}

private theorem embed_all (K : Type) [Field K]
    (L : ι → Type) [∀ i, Field (L i)] (l : ∀ i, K →+* L i) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (a : K →+* Ω),
      ∀ i, ∃ b : L i →+* Ω, ∀ x, b (l i x) = a x := by
  classical
  let R := MvPolynomial (Σ i, L i) K
  let M := FractionRing R
  let Ω := AlgebraicClosure M
  let j := (algebraMap M Ω).comp (algebraMap R M)
  refine ⟨Ω,inferInstance,inferInstance,j.comp (algebraMap K R), fun i => ?_⟩
  let := (l i).toAlgebra
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis K (L i)
  have := h.isAlgebraic
  let A := Algebra.adjoin K (Set.range (Subtype.val : s → _))
  let u : s → Σ t, L t := fun x => ⟨i,x⟩
  let f : A →ₐ[K] R :=
    (MvPolynomial.rename u).comp h.1.aevalEquiv.symm.toAlgHom
  let := (j.comp f.toRingHom).toAlgebra
  have : Module.IsTorsionFree A Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (((algebraMap M Ω).injective.comp (IsFractionRing.injective R M)).comp
      ((MvPolynomial.rename_injective u (fun x y e => by cases x; cases y; cases e; rfl)).comp
        h.1.aevalEquiv.symm.injective))
  let b : L i →ₐ[A] Ω := IsAlgClosed.lift
  exact ⟨b.toRingHom, fun x =>
    (b.commutes (algebraMap K A x)).trans (congrArg j (f.commutes x))⟩

variable {k : Type} [Field k]
open scoped TensorProduct

private theorem amalgamate {R S : Type} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S]
    (m : Submonoid R) (nz : (0:R) ∉ m)
    (f : ι → R →ₐ[k] S) (inj : ∀ i, Function.Injective (f i)) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (x : R →ₐ[k] Ω),
      (∀ g ∈ m, x g ≠ 0) ∧ ∀ i, ∃ y : S →ₐ[k] Ω, ∀ g, y (f i g) = x g := by
  obtain ⟨p,hp,_,d⟩ := Ideal.exists_le_prime_disjoint ⊥ m
    (Set.disjoint_left.mpr fun w h t => nz ((show w = 0 from h) ▸ t))
  obtain ⟨q,h,l⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := p))
  have := h.1.1
  choose t ht e using fun i => Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (f := (f i).toRingHom) (inj i) q h
  obtain ⟨Ω,fld,ac,a,w⟩ := embed_all q.ResidueField (fun i => (t i).ResidueField)
    (fun i => Ideal.ResidueField.map q _ _ (e i).symm)
  let x := a.comp (algebraMap R q.ResidueField)
  let := (x.comp (algebraMap k _)).toAlgebra
  refine ⟨Ω,fld,ac,inferInstance,⟨x,fun _ => rfl⟩,?_, fun i => ?_⟩
  · intro g m e
    apply Set.disjoint_right.mp d m
    exact l (Ideal.algebraMap_residueField_eq_zero.mp (a.injective (e.trans (map_zero _).symm)))
  · obtain ⟨b,v⟩ := w i
    let y := b.comp (algebraMap S (t i).ResidueField)
    have e' (g) : y (f i g) = x g := by
      specialize v (algebraMap R q.ResidueField g); rw [Ideal.ResidueField.map_algebraMap] at v; exact v
    exact ⟨⟨y, fun z => (congrArg y ((f i).commutes z)).symm.trans (e' _)⟩, e'⟩

open _root_.CategoryTheory Shadow Sites Opposite

namespace Shadow.Stage

variable {G : Ground} {A : Arena G} {W : Type} {P : Pool W}
  {M : Type} {m : M → Model k P} {B : Stage m}

private abbrev test {Ω : Type} [Field Ω] [Algebra k Ω] (x : B.Chart →ₐ[k] Ω) : B.stack.Test :=
  Record.Chart.test (CommAlgCat.ofHom x).op

section
variable {Ω : Type} [Field Ω] [Algebra k Ω] {x y z : B.Chart →ₐ[k] Ω}
private def Way (x y : B.Chart →ₐ[k] Ω) : Prop :=
  ∃ f : test x ⟶ test y, baseMap f = 𝟙 _

private theorem Way.trans (h : Way x y) (g : Way y z) : Way x z := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,g'⟩ := g
  exact ⟨f ≫ g,by rw [baseMap_comp,h,g',Category.id_comp]⟩

private theorem Way.step (x : B.Chart →ₐ[k] Ω) (p q) :
    Way (x.comp (B.rowMap p)) (x.comp (B.rowMap q)) := by
  let v (r) : test x ⟶ test (x.comp (B.rowMap r)) := Record.Chart.vgen r rfl
  have e (r) : baseMap (v r) = 𝟙 _ := Record.Chart.base_gen ..
  refine ⟨inv (v p) ≫ v q, ?_⟩
  rw [baseMap_comp,e,Category.comp_id]
  have t := congrArg baseMap (IsIso.hom_inv_id (v p))
  rwa [baseMap_comp,e,Category.id_comp,baseMap_id] at t
end

open TopologicalSpace

private theorem stranded {a : M} {s : Scores A (m a).R} [s.Play (m a)]
    [G.Top] [A.Top]
    (det : s.Detonates) (pure : s.PureScalar _)
    (l : B.Localizes a s)
    (T : ι → DisplayMap B.stack B.stack)
    (u : ι → B.Chart →ₐ[k] B.Chart) (inj : ∀ i, Function.Injective (u i))
    (push : ∀ {Ω : Type} [Field Ω] [Algebra k Ω] (i) (x : B.Chart →ₐ[k] Ω),
      ∃ f : (T i).obj (test x) ⟶ test (x.comp (u i)), baseMap f = 𝟙 _) :
    ∃ X : B.stack.Test,
      (∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω),
        X.base = op (CommAlgCat.of k Ω)) ∧
      (∀ K, ((B.umarks a s).patch K).on X = ⊤) ∧
      (∀ i, ∃ f : (T i).obj X ⟶ X, baseMap f = 𝟙 _) := by
  let v (i : Option ι) := i.elim (AlgHom.id k B.Chart) u
  have vi (i) : Function.Injective (v i) := by
    cases i
    · exact Function.injective_id
    · exact inj _
  obtain ⟨r,d⟩ := B.nat_columns
  let p := r 0
  let q := r 1
  let maps (i) := Algebra.TensorProduct.lift (B.rowMap p) ((B.rowMap q).comp (v i))
    (fun _ _ => Commute.all _ _)
  let M := (B.read a).comp (Algebra.TensorProduct.lift (.id k B.Chart) (.id k B.Chart)
    (fun _ _ => Commute.all _ _))
  have := s.nontrivial
  obtain ⟨Ω,fld,ac,alg,x,n,w⟩ := amalgamate ((IsUnit.submonoid _).comap M)
    (show ¬ IsUnit (M 0) by simp) maps (fun i => row_tensor det pure l.injective
      (fun x => (l.strict x).rat) (d (by decide : (0:ℕ) ≠ 1)) _ (vi i))
  let b := x.comp Algebra.TensorProduct.includeLeft
  let c := x.comp Algebra.TensorProduct.includeRight
  have along (i) : ∃ z, Way b z ∧ Way z b ∧ z.comp (v i) = c := by
    obtain ⟨y,h⟩ := w i
    have e : y.comp (B.rowMap p) = b := AlgHom.ext fun g => by
      have u := h (g ⊗ₜ 1)
      simp only [maps,Algebra.TensorProduct.lift_tmul,map_one,mul_one] at u
      exact u
    rw [← e]
    refine ⟨_,Way.step y p q,Way.step y q p, AlgHom.ext fun g => ?_⟩
    have u := h (1 ⊗ₜ g)
    simp only [maps,Algebra.TensorProduct.lift_tmul,map_one,one_mul] at u
    exact u

  refine ⟨test b,⟨Ω,fld,alg,ac,rfl⟩, fun K => ?_, fun i => ?_⟩
  · obtain ⟨_,_,e,_,g,t⟩ := l.gate_avoid (.baseOn K) isOpen_univ (Set.subset_univ _)
    have h : b g ≠ 0 := by
      apply n (g ⊗ₜ 1)
      obtain ⟨w,hw,_⟩ := t.2
      change IsUnit (M (g ⊗ₜ 1))
      simp [M,hw]
    rw [Marks.patch, Marks.m, Display.Eqn.patch_on, affD_eq_top_iff]
    apply Ideal.eq_top_of_isUnit_mem _ _ (show IsUnit (b g) from isUnit_iff_ne_zero.mpr h)
    rw [← ((B.umarks a s).ord _).map (Record.Chart.toChart (test b)), l.umarks_on,
      Record.Chart.base_toChart]
    exact Ideal.mem_map_of_mem _ (pass_mem (t.pass e))
  · have back : Way c b := by
      obtain ⟨z,_,k,e⟩ := along none
      rw [← e]; exact k
    obtain ⟨z,⟨f,hf⟩,_,e⟩ := along (some i)
    rw [← e] at back
    change Way (z.comp (u i)) b at back
    obtain ⟨g,hg⟩ := push i z
    obtain ⟨j,hj⟩ := back
    exact ⟨(T i).map f ≫ g ≫ j,
      by rw [baseMap_comp, baseMap_comp,DisplayMap.base_map,hf,hg,hj,Category.id_comp,Category.id_comp]⟩

end Shadow.Stage

namespace Tower.Level

open Context

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level)

/-- The isotropy example on the unary stack. -/
@[expose] public def Stranded : Prop :=
  ∃ X : L.stack.Test,
    (∃ (Ω : Type) (_ : Field Ω) (_ : Algebra B.k Ω) (_ : IsAlgClosed Ω),
      X.base = op (CommAlgCat.of B.k Ω)) ∧
    (∀ K, (L.onStack.patch K).on X = ⊤) ∧
    (∀ z, ∃ f : (L.stackTurn z).obj X ⟶ X, baseMap f = 𝟙 _)

public theorem stranded_of [L.CompactLaws] [L.CoreScores] [L.ExtraScores] [L.Table]
    [L.Supply] [L.score.Gates B.model]
    (edge : L.wires.LiveEdge) : L.Stranded := by
  have play := CoreScores.play (L := L)
  have : Scores.Play L.game.model L.score := play
  have : Scores.Gates L.game.model L.score :=
    inferInstanceAs (Scores.Gates B.model L.score)
  have det := L.frame_good.detonates L.wires.clearRoom edge
  let c := free L.ground.Z 1
  refine Stage.stranded (B := L.game.stage c) (a := 1) (s := L.score)
    det L.pureScalar L.operators.single_localizes L.stackTurn
    (fun z => L.game.map (L.game.plan (shift c z))) ?_ ?_
  · intro z
    apply Stage.Subst.map_injective
    intro x
    refine ⟨(shift c z⁻¹).act x, ?_⟩
    change (shift c z).act _ = _
    rw [← Context.comp_act, ← shift_mul, mul_inv_cancel, shift_one, Context.id_act]
  · intros
    exact ⟨𝟙 _,baseMap_id _⟩


local notation "c" => free L.ground.Z 1

/-- A stack test, viewed as an ambient curve test (one leg). -/
public noncomputable abbrev ashore (r : Bool) (X : L.stack.Test) :
    (L.game.curve r).site.Test :=
  (L.game.curve r).test X (L.game.good_close r (fun _ _ => Subsingleton.elim (α := Fin 1) _ _) _)

/-- The tautological label to Y distinguishes translates, even on the separated curve. -/
@[expose] public def Contrast : Prop :=
  ∀ (X : L.stack.Test), Nontrivial X.base.unop →
    (∀ K, (L.onStack.patch K).on X = ⊤) →
    ∀ r s (z : L.ground.Z), z ≠ 1 →
      (L.game.curve r).objectPt s (L.ashore r X) (𝟙 c) ≠
        (L.game.curve r).objectPt s (L.ashore r X) (shift c z)

public theorem contrast_of [L.CompactLaws] [L.CurveFacts] [L.ground.IntersectionRules] :
    L.Contrast := by
  intro X n h r s z e eq
  let F := L.game.curve r
  let i := (𝟙 c : c ⟶ c).label 0
  have := L.curveRules.tubeLaw r
  have rel : F.Rel (L.ashore r X) i (z • i) := by
    have g : z • i = (shift c z).label 0 := Label.ext rfl (mul_one z)
    rw [g]
    exact (F.objectPt_eq.mp (F.eq_pt_true_of_eq eq)) 0
  obtain ⟨K,_,f⟩ := (L.curveRules.laws r s).fixed e
  have eqn := (f _ _).mp rel
  rw [Marks.m,L.curveRules.line_on] at eqn

  have id : i.toOne = 𝟙 c :=
    Context.hom_ext fun j => (Subsingleton.elim (α := Fin 1) j 0) ▸ rfl
  rw [id] at eqn
  change (L.onStack.m K).on ((L.game.diagram.map (𝟙 c)).obj X) = ⊥ at eqn
  specialize h K
  rw [Marks.patch, Display.Eqn.patch_on, affD_eq_top_iff] at h
  rw [← (L.onStack.m K).map (L.game.diagram.unit X),h,Ideal.map_top] at eqn
  exact top_ne_bot eqn

end Tower.Level
end OAI.NumberTheory.Langlands.FundamentalCurve
