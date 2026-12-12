module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Torus
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionGeometry
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTimes
import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Total
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Topology.Covering.AddCircle

/-!
# Kuga–Sato fiber torus

Monodromy includes shears, hence fiber restrictions are invariant
under all of SL₂(ℤ) and in particular insensitive to diamonds.
-/

@[expose] public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Transcendence.Betti

private lemma BettiRegular.pi {ι : Type} [Finite ι] {Z : ι → Type} [∀ i, TopologicalSpace (Z i)]
    (h : ∀ i, BettiRegular (Z i)) : BettiRegular (∀ i, Z i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl => exact .discrete
  | inr hn =>
    let i := hn.some
    have : Nat.card {j // j ≠ i} < Nat.card ι := by
      let := Fintype.ofFinite ι
      simpa [Nat.card_eq_fintype_card] using
        Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)
    exact ((h i).prod (BettiRegular.pi (fun j : {j // j ≠ i} => h j))).homeomorph
      (Homeomorph.piSplitAt i Z).symm
termination_by Nat.card ι

private lemma BettiRegular.unitAddCircle : BettiRegular UnitAddCircle := by
  refine .of_local (fun x => ?_)
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨e,hz,he⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) z
  exact ⟨e.target, e.open_target, by
      change (z : UnitAddCircle) ∈ e.target
      rw [congrFun he z]; exact e.map_source hz,
    (BettiRegular.normed.isOpen e.open_source).homeomorph e.toHomeomorphSourceTarget⟩

end OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open UpperHalfPlane CongruenceSubgroup MatrixGroups
open CategoryTheory AlgebraicGeometry Betti

variable {m M : ℕ}

namespace FiberTorus

abbrev Coord (m : ℕ) := Fin m → Fin 2 → ℝ
abbrev T (m : ℕ) := Fin m → Fin 2 → UnitAddCircle

lemma regular : BettiRegular (T m) :=
  .pi (fun _ => .pi (fun _ => .unitAddCircle))

lemma finite : MVFinite (T m) := .pi (fun _ => .torus)

lemma gen {K : Type} [Field K] : DegreeOneGenerated K (T m) :=
  .pi (fun _ => .torus) (fun _ => .torus)

def π : Coord m →+ T m where
  toFun x i j := x i j
  map_add' _ _ := rfl
  map_zero' := rfl

lemma openQuotientMap : IsOpenQuotientMap (π (m := m)) :=
  .piMap (fun _ => .piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk))

variable (A B : Matrix (Fin 2) (Fin 2) ℤ)

/-- Right matrix action. -/
def act (m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ →+ C(T m,T m) where
  toFun A :=
    { toFun := fun x i j => ∑ k, A k j • x i k
      continuous_toFun := by fun_prop }
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_smul, Finset.sum_add_distrib]

lemma act_apply (x : T m) (i j) :
    act m A x i j = ∑ k, A k j • x i k := rfl

@[simp] lemma act_one : act m 1 = .id _ := by
  ext
  simp [act_apply, Matrix.one_apply, ite_smul]

lemma act_mul : act m (A*B) = (act m B).comp (act m A) := by
  ext x i j
  simp only [ContinuousMap.comp_apply, act_apply, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

def actCoord (x : Coord m) : Coord m :=
  fun i j => ∑ k, A k j • x i k

lemma act_π (x : Coord m) : act m A (π x) = π (actCoord A x) := by
  funext i j
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change ∑ k, A k j • f (x i k) = f (∑ k, A k j • x i k)
  simp only [map_sum, map_zsmul]

/-- Convert period coordinates to the complex fiber. -/
def period (M : ℕ) (z : ℍ) : (Fin 2 → ℝ) →+ ℂ where
  toFun x := (M * (z : ℂ)) * x 0 + x 1
  map_zero' := by simp
  map_add' _ _ := by simp; ring

lemma period_apply (z : ℍ) (x) :
    period M z x = (M * (z : ℂ)) * x 0 + x 1 := rfl

lemma period_bijective (h : 0 < M) (z : ℍ) :
    Function.Bijective (period M z) := by
  have left : Function.LeftInverse (KCover.flat (times M z)) (period M z) := by
    intro x
    exact funext (KCover.flat_unique _ _ _ (by rw [coe_times h]; rfl))
  refine ⟨left.injective, fun t => ⟨KCover.flat (times M z) t, ?_⟩⟩
  rw [period_apply, ← coe_times h, KCover.flat_eq]

lemma period_actCoord [NeZero M] {γ δ : SL(2,ℤ)} (h : Rescale M γ δ)
    (z : ℍ) (x : Coord m) (i) :
    period M z (actCoord δ x i) / denom γ z =
      period M (γ • z) (x i) := by
  rw [period_apply, period_apply, ← coe_times (NeZero.pos M),
    ← coe_times (NeZero.pos M), h.smul, ← h.denom_eq,
    div_eq_iff (denom_ne_zero δ (times M z)), mul_comm _ (denom ..), mul_add,
    ← mul_assoc, denom_mul, denom_SL]
  simp [actCoord, Fin.sum_univ_two]
  ring

end FiberTorus

open FiberTorus

namespace Model

variable (S : Model M)

lemma exp_period_eq_zero (z : ℍ) (x : Fin 2 → ℝ) :
    S.exp z (period M z x) = 0 ↔
    ∀ j, (x j : UnitAddCircle) = 0 := by
  rw [S.ker_exp]
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨a,b,h⟩
    have hx : x = ![(a : ℝ),(b : ℝ)] := by
      apply (period_bijective (M := M) (by have := S.hM; omega) z).injective
      rw [h, period_apply]
      simp [mul_comm]
    subst x
    intro j
    fin_cases j
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
  · intro h
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := h 1
    exact ⟨a,b, by rw [period_apply, ← ha, ← hb]; push_cast; ring⟩

lemma exp_period_eq (z : ℍ) (x y : Fin 2 → ℝ) :
    S.exp z (period M z x) = S.exp z (period M z y) ↔
    ∀ j, (x j : UnitAddCircle) = (y j : UnitAddCircle) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, S.exp_period_eq_zero]
  simp [sub_eq_zero]

def fromCoords : C(ℍ × Coord m, (S.kuga m).pt Qc) where
  toFun x := S.unif (x.1, fun i => period M x.1 (x.2 i))
  continuous_toFun := by
    have h : Continuous (S.unif (n := m)) :=
      continuous_iff_continuousAt.mpr (fun w => (S.chart_unif w).continuousAt)
    refine h.comp (continuous_fst.prodMk ?_)
    simp_rw [period_apply]
    fun_prop

lemma fromCoords_eq (z : ℍ) (x y : Coord m) :
    S.fromCoords (z,x) = S.fromCoords (z,y) ↔ π x = π y := by
  simp only [fromCoords, ContinuousMap.coe_mk]
  constructor
  · intro h
    refine funext fun i => funext ((S.exp_period_eq z _ _).mp (AGp.pt.ext ?_))
    simpa using congrArg (fun p => ((S.kProj i).pt p).val) h
  · intro h
    refine S.kuga_pt_ext (by simp) (fun i => Subtype.ext ?_)
    simpa using congrArg AGp.pt.val ((S.exp_period_eq z _ _).mpr (congrFun (congrFun h i)))

lemma exists_fromTorus (m : ℕ) :
    ∃ f : C(ℍ × T m, (S.kuga m).pt Qc), ∀ z x, f (z, π x) = S.fromCoords (z,x) := by
  let h := IsOpenQuotientMap.prodMap (IsOpenQuotientMap.id (X := ℍ))
    (openQuotientMap (m := m))
  let p := ContinuousMap.mk _ h.continuous
  have hp : IsQuotientMap p := h.isQuotientMap
  have hf : Function.FactorsThrough S.fromCoords p := by
    rintro ⟨z,x⟩ ⟨w,y⟩ he
    obtain rfl : z = w := congrArg Prod.fst he
    exact (S.fromCoords_eq z x y).mpr (congrArg Prod.snd he)
  exact ⟨hp.lift _ hf, fun z x => DFunLike.congr_fun (hp.lift_comp _ hf) (z,x)⟩

def fromTorus (m : ℕ) : C(ℍ × T m, (S.kuga m).pt Qc) :=
  (S.exists_fromTorus m).choose

def torus (m : ℕ) (z : ℍ) : C(T m, (S.kuga m).pt Qc) :=
  (S.fromTorus m).comp ((.const _ z : C(T m,ℍ)).prodMk (.id _))

lemma torus_eq (z : ℍ) (x : Coord m) :
    S.torus m z (π x) = S.unif (z, fun i => period M z (x i)) :=
  (S.exists_fromTorus m).choose_spec _ _

lemma torus_homotopic (m : ℕ) (z w : ℍ) :
    (S.torus m z).Homotopic (S.torus m w) := by
  refine .comp (.refl _) (.prodMk ?_ (.refl _))
  exact ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined z w)

lemma torus_bijOn (m : ℕ) (z : ℍ) :
    Set.BijOn (S.torus m z) Set.univ ((S.kBase m).pt ⁻¹' {S.u z}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    obtain ⟨x,rfl⟩ := openQuotientMap.surjective x
    rw [torus_eq]
    exact S.unif_base _
  · intro x _ y _ h
    obtain ⟨x,rfl⟩ := openQuotientMap.surjective x
    obtain ⟨y,rfl⟩ := openQuotientMap.surjective y
    rw [torus_eq, torus_eq] at h
    exact (S.fromCoords_eq z ..).mp h
  · intro x hx
    change (S.kBase m).pt x = S.u z at hx
    choose t ht using fun i =>
      (S.surj_exp z).comp (period_bijective (M := M) (by have := S.hM; omega) z).surjective
        (S.E.mkPt _ (congrArg Subtype.val ((S.kProj_pt_over x i).trans hx)))
    refine ⟨π t, trivial, ?_⟩
    rw [torus_eq]
    refine S.kuga_pt_ext (by simp [hx]) (fun i => ?_)
    rw [S.unif_proj]
    exact Subtype.ext (congrArg AGp.pt.val (ht i))

lemma torus_zsmul (z : ℍ) (a : ℤ) (x : T m) :
    S.torus m z (a • x) = (S.kScale (fun _ => a)).pt (S.torus m z x) := by
  obtain ⟨x,rfl⟩ := openQuotientMap.surjective x
  simp only [← map_zsmul, torus_eq, Pi.smul_apply, kScale_unif]
  simp only [map_zsmul]
  simp only [zsmul_eq_mul]

lemma diamond_torus_act (m : ℕ) (γ : Gamma0 M) {δ} (h : Rescale M γ δ) (z : ℍ) :
    ((S.kDiamond γ m).an Qc).comp ((S.torus m z).comp (act m δ)) =
      S.torus m (γ.val • z) := by
  have : NeZero M := ⟨by have := S.hM; omega⟩
  apply ContinuousMap.ext
  intro x
  obtain ⟨x,rfl⟩ := openQuotientMap.surjective x
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, act_π, torus_eq, torus_eq]
  simp only [SFT.Hom.an_apply, kDiamond_unif, period_actCoord h]

lemma kDiamond_gamma1 (m : ℕ) (γ : Gamma0 M) (h : γ.val ∈ Gamma1 M) :
    S.kDiamond γ m = 𝟙 _ := by
  refine S.kuga_eq_iff_unif.mpr (fun w => ?_)
  simpa [Deck.act] using S.unif_deck ⟨_,h,0,0⟩ w

lemma torus_act_homotopic (m : ℕ) {δ : SL(2,ℤ)} (hδ : δ ∈ Gamma M) (z : ℍ) :
    ((S.torus m z).comp (act m δ)).Homotopic (S.torus m z) := by
  rw [Gamma_mem] at hδ
  obtain ⟨γ,h⟩ := Rescale.exists_of_top_right hδ.2.1
  have mem : γ ∈ Gamma1 M :=
    (Gamma1_mem ..).mpr ⟨by rw [← h.a, hδ.1], by rw [← h.d, hδ.2.2.2], Gamma0_mem.mp h.gamma0⟩
  have eq := S.diamond_torus_act m ⟨γ,h.gamma0⟩ h z
  rw [S.kDiamond_gamma1 _ _ mem] at eq
  simp at eq
  rw [eq]
  exact S.torus_homotopic ..

end Model

variable {K : Type} [Field K] [CharZero K] {i : ℤ}

namespace FiberTorus

lemma pull_act_all (hM : M ≠ 0) (x : cohom K (T m) i)
    (h : ∀ δ ∈ Gamma M, pullH K (act m δ) i x = x) (δ : SL(2,ℤ)) :
    pullH K (act m δ) i x = x := by
  let P := fun A => pullH K (act m A) i x = x
  have one : P 1 := by simp [P]
  have mul {A B} (ha : P A) (hb : P B) : P (A*B) := by
    unfold P
    rw [act_mul, pullH_comp_apply, hb, ha]
  have shear (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : ∀ n : ℤ, (1+n•A).det = 1) (n : ℤ) :
      P (1+n•A) := by
    unfold P
    rw [map_add, map_zsmul]
    refine gen.shear finite x _ _ _ ?_ n
    have hinj : Function.Injective (fun k : ℤ => (M : ℤ)*k) :=
      mul_right_injective₀ (by exact_mod_cast hM)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k,rfl⟩
    rw [Set.mem_ofPred, ← map_zsmul, ← map_add]
    exact h ⟨_, hA _⟩ (Gamma_mem.mpr (by
      simp only [Matrix.add_apply, Matrix.smul_apply]
      simp))
  have u := shear !![0,1;0,0] (fun n => by simp [Matrix.det_fin_two])
  have l := shear !![0,0;1,0] (fun n => by simp [Matrix.det_fin_two])
  change P δ
  have hδ : δ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hδ using Subgroup.closure_induction with
  | one => exact one
  | mul _ _ _ _ hx hy => exact mul hx hy
  | inv a _ ha =>
    unfold P
    calc
      _ = pullH K (act m (a⁻¹*a : SL(2,ℤ))) i x := by
        change _ = pullH K (act m ((a⁻¹).val*a.val)) i x
        rw [act_mul, pullH_comp_apply, ha]
      _ = x := by rw [inv_mul_cancel]; exact one
  | mem a ha =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · rw [show ModularGroup.S.val =
          (1+(-1:ℤ) • !![0,1;0,0]) * (1+(1:ℤ) • !![0,0;1,0]) * (1+(-1:ℤ) • !![0,1;0,0]) from by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]]
      exact mul (mul (u (-1)) (l 1)) (u (-1))
    · rw [show ModularGroup.T.val = (1+(1:ℤ) • !![0,1;0,0]) from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]]
      exact u 1

end FiberTorus

namespace Model

variable (S : Model M)

/-- Diamond pullback does not affect restriction of cohomology to fibers. -/
lemma pull_torus_diamond (γ : Gamma0 M) (z : ℍ) (x : cohom K ((S.kuga m).pt Qc) i) :
    pullH K (S.torus m z) i (pullH K ((S.kDiamond γ m).an Qc) i x) =
      pullH K (S.torus m z) i x := by
  obtain ⟨δ,h⟩ := Rescale.exists_of_gamma0 γ.property
  have inv (y) : pullH K (act m δ) i (pullH K (S.torus m z) i y) =
      pullH K (S.torus m z) i y := by
    refine pull_act_all (M := M) (by have := S.hM; omega) _ (fun g hg => ?_) δ
    rw [← pullH_comp_apply, pullH_eq_of_homotopic _ (S.torus_act_homotopic m hg _)]
  rw [← inv, ← pullH_comp_apply, ← pullH_comp_apply,
    S.diamond_torus_act _ _ h, pullH_eq_of_homotopic _ (S.torus_homotopic m _ z)]

end Model

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
