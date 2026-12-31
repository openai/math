module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Compare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.RecoveryCoverAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverInduction
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageFiber
import OAI.NumberTheory.Langlands.FundamentalCurve.CalibrationSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away

/-!
# Inertia calculations
-/

/-!
## Geometric test points

The only covering sieve is top. This justifies reading points and inertia
directly in presentations. Also every affine point lifts to a geometric one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites _root_.CategoryTheory

open Opposite
namespace Sites
variable {k : Type} [CommRing k] {S : Aff k} {D : Display k}

namespace Geometric

lemma field (h : Geometric S) : IsField S.unop := by
  obtain ⟨K,_,_,_,rfl⟩ := h
  exact Field.toIsField K

lemma split_positive {A : Aff k} (h : Geometric S) (f : A ⟶ S)
    (hf : PositiveFree f) : ∃ g, g ≫ f = 𝟙 _ := by
  obtain ⟨K,_,_,_,rfl⟩ := h
  let : Algebra K A.unop := (coeff f).toRingHom.toAlgebra
  obtain ⟨n,⟨b⟩⟩ := hf
  change Module.Basis _ K _ at b
  have : Module.Finite K A.unop := Module.Finite.of_basis b
  have : Nontrivial A.unop := ⟨_, _, b.ne_zero 0⟩
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A.unop
  let g : A.unop →ₐ[K] K := IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K m)
  have : IsScalarTower k K A.unop :=
    IsScalarTower.of_algebraMap_eq fun a => ((coeff f).commutes a).symm
  refine ⟨(CommAlgCat.ofHom (g.restrictScalars k)).op, ?_⟩
  apply Quiver.Hom.unop_inj
  ext x
  exact g.commutes _

lemma split_aff {ι : Type} {A : ι → Aff k} (h : Geometric S) (f : ∀ i, A i ⟶ S)
    (hf : AffBasic f) : ∃ i g, g ≫ f i = 𝟙 _ := by
  rcases hf with ⟨a,ha,p⟩|⟨⟨hi,_⟩,z⟩
  · let := h.field.toField
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! e
      exact top_ne_bot (ha.symm.trans (Ideal.span_eq_bot.mpr (by rintro _ ⟨i,rfl⟩; exact e i)))
    obtain ⟨g,hg⟩ := IsPrincipal.exists_lift (f := (f i).unop) (p i) (𝟙 _) (isUnit_iff_ne_zero.mpr hi)
    exact ⟨i,g.op,Quiver.Hom.unop_inj hg⟩
  · obtain ⟨i⟩ := hi
    exact ⟨i,h.split_positive _ (z i)⟩

lemma split_basic {X : D.Test} (h : Geometric X.base) (c : BasicCover X) :
    ∃ i g, g ≫ c.f i = 𝟙 _ := by
  obtain ⟨i,g,e⟩ := h.split_aff _ c.basic
  obtain ⟨l,hl,_⟩ := (c.cartesian i).exists_lift (𝟙 X) g ((baseMap_id _).trans e.symm)
  exact ⟨i,l,hl⟩

/-- Only maximal sieve covers. -/
theorem split [IsSite D] {X : D.Test} (h : Geometric X.base)
    {R : Sieve X} (hR : R ∈ D.J X) : R (𝟙 X) := by
  suffices ∀ (Y : D.Test) (S : Sieve Y), Built S → ∀ f : X ⟶ Y, S f from
    this _ R (.of_mem hR) _
  intro Y S b
  induction b with
  | leaf e =>
    intro f
    simpa using Sieve.downward_closed _ e f
  | node c _ ih =>
    intro f
    obtain ⟨i,g,e⟩ := h.split_basic (c.pull f)
    rw [← Category.id_comp f, ← e, Category.assoc, (c.square f i).w, ← Category.assoc]
    exact ih i _

/-- Realize each prime by geometric specialization. -/
theorem lift (x : S.space) : ∃ T, Geometric T ∧ ∃ f : T ⟶ S, RingHom.ker (coeff f) = x.asIdeal := by
  let K := x.asIdeal.ResidueField
  let f : S.unop →+* AlgebraicClosure K :=
    (algebraMap K _).comp (algebraMap _ K)
  let : Algebra k (AlgebraicClosure K) := (f.comp (algebraMap k _)).toAlgebra
  let g : S.unop →ₐ[k] AlgebraicClosure K := ⟨f,fun _ => rfl⟩
  refine ⟨op (CommAlgCat.of k _), ⟨_, _, _, inferInstance,rfl⟩, (CommAlgCat.ofHom g).op, ?_⟩
  ext a
  change algebraMap K _ (algebraMap _ K a) = 0 ↔ _
  rw [map_eq_zero]
  simp [K]

end Geometric

theorem realizes_eqn [IsPrest D] {I : D.Eqn} (h : I ≠ ⊤) :
    ∃ X, Geometric X.base ∧ I.on X = ⊥ := by
  obtain ⟨X,hX⟩ : ∃ X, I.on X ≠ ⊤ := by
    by_contra! e
    exact h (Display.Eqn.ext e)
  obtain ⟨m,hm,hIm⟩ := Ideal.exists_le_maximal _ hX
  obtain ⟨S,hS,f,hf⟩ := Geometric.lift (S := X.base) ⟨m,hm.isPrime⟩
  obtain ⟨y,g,_,e⟩ := IsPrest.hasLift X f
  refine ⟨⟨_,y⟩, hS, ?_⟩
  rw [← I.map g, e, Ideal.map_eq_bot_iff_le_ker, hf]
  exact hIm

namespace Frame

theorem realizes_stage {Z : Type} [Group Z] (F : Frame k Z) [F.Vertical]
    {c : Context Z} (hc : F.FullAt c) {I : (F.stage true c).Eqn} (h : I ≠ ⊤) :
    ∃ X, Geometric X.base ∧ I.on X = ⊥ := by
  let H := (F.returnHome hc).comp (F.quot c)
  have prop : I.restrict H ≠ ⊤ := by
    intro e
    refine h (Display.Eqn.ext (fun X => ?_))
    let A := F.evalObj (F.under X) (F.label X)
    let f : X ⟶ H.obj A := F.toHome (F.agree_refl ..) (𝟙 _)
    have eq : I.on (H.obj A) = ⊤ := congrArg (fun J => J.on A) e
    rw [← I.map f, eq, Ideal.map_top]
    rfl
  obtain ⟨A,hA,e⟩ := realizes_eqn prop
  exact ⟨H.obj A,hA,e⟩

end Frame
end Sites

end OAI.NumberTheory.Langlands.FundamentalCurve

end
end

/-!
## Inertia

FC:over:inertia (given the order laws). Also the formula for the fixed subobject.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites _root_.CategoryTheory

namespace Ground
lemma fixed_pattern {G : Ground} [G.Places] [G.IntersectionRules] {z : G.Z} (hz : z ≠ 1) :
    ∃ s : TopologicalSpace.Compacts G.Pt, (∀ x, x ∈ s ↔ z • x = x) ∧
      G.Restriction z 1 (.single 1 0) (.baseOn s) := by
  obtain ⟨c,h⟩ := IntersectionRules.restrict (b := .single 1 0) (x := z) (y := 1)
    (by rw [div_one]; exact hz)
  refine ⟨c.foot, ?_, ⟨h.carrier, ?_⟩⟩
  · intro x
    change x ∈ c.carrier ↔ _
    rw [h.carrier]
    change (∃ d : G.Z, d • x = x ∧ z*d/1 = 1) ↔ _
    simp [mul_eq_one_iff_eq_inv', inv_smul_eq_iff]
    exact eq_comm
  · intro x
    change ENNReal.ofReal 0 = _
    rw [Pattern.single_zero]
    simp [D]

end Ground

variable {k : Type} [CommRing k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]

namespace Sites.Frame
open Context

variable {F : Frame k G.Z} {M : Marks G.Pt (F.pow 1)} {N : Marks G.Z (F.pow 2)}
  (h : F.PatternLaws true M N)

/-- Fixed at a point, i.e. the moved and original labels agree. -/
def FixedLabel (F : Frame k G.Z) (X : (F.pow 1).Test) (z : G.Z) : Prop :=
  F.Agree true (F.under X) (F.label X ≫ Context.shift _ z) (F.label X)

include h in
/-- FC:topos:fixed: equation of fixed points, checked on labels as usual. -/
theorem PatternLaws.fixedLabel [G.Places] [G.IntersectionRules] [F.TubeLaw] {z : G.Z}
    (hz : z ≠ 1) :
    ∃ s : TopologicalSpace.Compacts G.Pt, (∀ x, x ∈ s ↔ z • x = x) ∧
      ∀ X, F.FixedLabel X z ↔ (M.m s).on X = ⊥ := by
  obtain ⟨s,hs,R⟩ := Ground.fixed_pattern hz
  refine ⟨s,hs, fun X => ?_⟩
  unfold Marks.m
  rw [← h.transverse (by rw [div_one]; exact hz) R]
  rw [FixedLabel, agree_true, Fin.forall_fin_one, F.rel_iff, Contact, h.tube (F.under X)]
  let a := F.label X
  have e : a ≫ pairDiag z 1 =
      pair ((a ≫ Context.shift _ z).label 0) (a.label 0) :=
    two_ext rfl (one_smul G.Z (a.label 0))
  rw [← e]

omit [ContinuousConstSMul G.Z G.Pt] in
theorem inertia_iff_fixed {H : Type} [Group H] (ψ : H →* G.Z)
    (X : (F.unaryDeck ψ).quot.Test) (h : H) :
    (∃ f : X ⟶ X, (F.unaryAct ψ).proj.map f = 𝟙 _ ∧ (F.unaryDeck ψ).tag f = h) ↔
      F.FixedLabel ((F.unaryDeck ψ).up X) (ψ h) := by
  let A := F.unaryAct ψ
  constructor
  · rintro ⟨f,e,rfl⟩
    have m := (F.unaryAct ψ).matches_tag f
    rw [e, Presentation.matches_id] at m
    exact m
  · intro g
    exact ⟨A.arr h (𝟙 _) ((Presentation.matches_id ..).mpr g), rfl, rfl⟩

omit [ContinuousConstSMul G.Z G.Pt] in
theorem fixedLabel_one (X : (F.pow 1).Test) : F.FixedLabel X 1 := by
  unfold FixedLabel
  rw [show Context.shift _ (1:G.Z) = 𝟙 (free G.Z 1) from rfl, Category.comp_id]
  exact F.agree_refl ..

variable [G.Places] [G.IntersectionRules] [F.Vertical] [F.TubeLaw]
  (s : M.Spectrum (F.turnOne true))

omit [ContinuousConstSMul G.Z G.Pt] [G.Places]
  [G.IntersectionRules] [F.Vertical] [F.TubeLaw] in
private theorem geo (X : (F.pow 1).Test) (g : Geometric X.base) :
    ∃ q : X.base.space, ∀ t,
      q ∉ (M.patch t).on X ↔ (M.m t).on X = ⊥ := by
  let := g.field.toField
  refine ⟨⟨⊥,Ideal.isPrime_bot⟩, fun t => ?_⟩
  rw [Marks.patch, Display.Eqn.patch_on, mem_affD, not_not]
  exact le_bot_iff

include h s

theorem PatternLaws.inertias (full : F.FullAt (free G.Z 1)) :
    F.Inertias M where
  all_points x := F.realizes_stage full
    (fun e => (s.point_coatom x).1 ((M.m {x}).patch_eq_top_iff.mpr e))
  disjoint {x y X} g gx gy := by
    obtain ⟨q,hq⟩ := geo (M := M) X g
    by_contra ne
    have U : M.patch {x} ⊔ M.patch {y} = ⊤ :=
      (s.point_coatom x).2 _ (lt_of_le_not_ge le_sup_left
        (fun e => ne (s.le_point.mp (le_sup_right.trans e))))
    have : q ∈ (M.patch {x} ⊔ M.patch {y}).on X := by rw [U]; trivial
    rcases this with h|h
    · exact (hq _).mpr gx h
    exact (hq _).mpr gy h
  equation ψ X g z := by
    rw [inertia_iff_fixed]
    by_cases hz : ψ z = 1
    · simp [hz, fixedLabel_one]
    let Y := (F.unaryDeck ψ).up X
    obtain ⟨t,ht,e⟩ := h.fixedLabel hz
    obtain ⟨q,hq⟩ := geo (M := M) Y g
    rw [e Y, ← hq, s.union, or_iff_right hz]
    push Not
    simp_rw [hq, ht, Marks.OnPoint]
    exact exists_congr fun _ => and_comm
  injective ψ _ _ _ e d := (F.unaryAct ψ).hom_ext d e

end Sites.Frame

namespace Game
variable {k : Type} [Field k] {g : Game G k}

omit [ContinuousConstSMul G.Z G.Pt] in
lemma curve_fullOne (g : Game G k) (res) :
    (g.curve res).FullAt (Context.free G.Z 1) := by
  exact g.good_close res (fun i j => Subsingleton.elim (α := Fin 1) i j)

theorem CurveRules.inertias [G.Places] [G.IntersectionRules]
    {A : Arena G} {s : Scores A g.R} (c : g.CurveRules s) (res)
    (u : (g.line res s true).Unary ((g.curve res).turnOne true)) :
    (g.curve res).Inertias (g.line res s true) := by
  have := c.tubeLaw res
  exact (c.laws res true).inertias u.spectrum (g.curve_fullOne _)

end Game
end OAI.NumberTheory.Langlands.FundamentalCurve

end
end
