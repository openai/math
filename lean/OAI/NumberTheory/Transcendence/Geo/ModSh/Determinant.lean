module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.ExteriorTop
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist

/-!
# Determinants of short exact sequences

For a short exact sequence of sheaf modules whose first and last terms
have stalkwise bases of sizes `a`, `c` respectively, we give the determinant
isomorphism `ModSh.detExact`. Use compatible bases and determinants of
block triangular matrices to construct and characterize it on stalks,
then deduce it is a sheaf morphism by that characterization.

Also the determinant isomorphism for a sum of lines (in the context of
`LineBundle`), and as a corollary the computation of the isomorphism class
for a module resolved by two sums of lines, or of line bundle powers:
`ModSh.det_quotient_lines`, `ModSh.det_quotient_powers`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped TensorProduct
open Module

namespace Wedge

variable {R : Type*} [CommRing R]
  {A : Type*} [AddCommGroup A] [Module R A]
  {B : Type*} [AddCommGroup B] [Module R B]
  {C : Type*} [AddCommGroup C] [Module R C]
  {a b c : ℕ}
  (i : A →ₗ[R] B) (p : B →ₗ[R] C)

/-- In a short exact sequence of finite free modules, there is a basis of
the middle module compatible (at least through determinant) with the bases
at either end. -/
lemma exists_det_basis (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Function.Surjective p)
    (α : Basis (Fin a) R A) (γ : Basis (Fin c) R C) :
    ∃ β : Basis (Fin (a + c)) R B, ∀ x y,
      β.det (Fin.append (i ∘ x) y) = α.det x * γ.det (p ∘ y) := by
  have := Module.Free.of_basis γ
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨e, hi', hp'⟩ := h.splitSurjectiveEquiv hi ⟨s, hs⟩
  refine ⟨((α.prod γ).map e.symm).reindex finSumFinEquiv, fun x y ↦ ?_⟩
  rw [Basis.det_reindex, Basis.det_map, LinearEquiv.symm_symm, Basis.det_apply,
    Basis.det_apply, Basis.det_apply, ← Matrix.det_fromBlocks_zero₂₁ _
      (α.toMatrix (Prod.fst ∘ e ∘ y))]
  apply congrArg Matrix.det
  ext u v
  cases u <;> cases v <;>
    simp [hi', hp', Basis.toMatrix_apply]

lemma exists_detExact (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Function.Surjective p)
    (ha : Nonempty (Basis (Fin a) R A)) (hc : Nonempty (Basis (Fin c) R C))
    (hb : a + c = b) :
    ∃ e : Wedge R a A ⊗[R] Wedge R c C ≃ₗ[R] Wedge R b B, ∀ x y,
      e (x ⊗ₜ[R] map c p y) = mul hb (map a i x) y := by
  subst b
  obtain ⟨α⟩ := ha
  obtain ⟨γ⟩ := hc
  obtain ⟨β, hβ⟩ := exists_det_basis i p hi h hp α γ
  refine ⟨TensorProduct.congr (volume α) (volume γ) ≪≫ₗ TensorProduct.lid R R ≪≫ₗ
    (volume β).symm, fun x y ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.lid_tmul, smul_eq_mul, LinearEquiv.symm_apply_eq]
  refine DFunLike.congr_fun (ext_top α
    (f := (LinearMap.mulRight R (volume γ (map c p y))).comp (volume α).toLinearMap)
    (g := (volume β).toLinearMap.comp (((mul rfl).flip y).comp (map a i))) ?_) x
  let x₀ := wedge R a α
  refine DFunLike.congr_fun (ext (f := (LinearMap.mulLeft R (volume α x₀)).comp
    ((volume γ).toLinearMap.comp (map c p)))
    (g := (volume β).toLinearMap.comp (mul rfl (map a i x₀))) ?_) y
  intro v
  simp [x₀, hβ]

lemma unique_detExact (hp : Function.Surjective p) (hb : a + c = b)
    {e e' : Wedge R a A ⊗[R] Wedge R c C ≃ₗ[R] Wedge R b B}
    (he : ∀ x y, e (x ⊗ₜ[R] map c p y) = mul hb (map a i x) y)
    (he' : ∀ x y, e' (x ⊗ₜ[R] map c p y) = mul hb (map a i x) y) :
    e = e' := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x z
  obtain ⟨y, rfl⟩ := map_surjective hp z
  exact (he x y).trans (he' x y).symm

end Wedge

namespace ModSh

section

variable {X : Site} {R : RingSh X} {M : ModSh R}
  {A : X.pt → Type*} {a : Sheets A} {g : ∀ p, A p → M p}

lemma Generates.equiv_iff (h : Generates M a g)
    (N : ModSh R) (u : ∀ p, M p ≃ₗ[R p] N p) :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔ a.Map N.sheets (fun p x ↦ u p (g p x)) :=
  h.map_iff N (fun p ↦ (u p).toLinearMap)

end

section Exact

variable {X : Site} {R : RingSh X}
  {A : ModSh R} {B : ModSh R} {C : ModSh R}
  {a b c : ℕ}
  (i : A.Hom B) (p : B.Hom C)
  (hi : ∀ x, Function.Injective (i x))
  (h : ∀ x, Function.Exact (i x) (p x))
  (hp : ∀ x, Function.Surjective (p x))
  (ha : ∀ x, Nonempty (Basis (Fin a) (R x) (A x)))
  (hc : ∀ x, Nonempty (Basis (Fin c) (R x) (C x)))
  (hb : a + c = b)

include hi h hp ha hc hb

lemma exists_detExact :
    ∃ e : ((A.exterior a).tensor (C.exterior c)).Equiv (B.exterior b), ∀ x s t,
      e x (s ⊗ₜ[R x] Wedge.map c (p x) t) = Wedge.mul hb (Wedge.map a (i x) s) t := by
  choose e he using fun x ↦ Wedge.exists_detExact (i x) (p x)
    (hi x) (h x) (hp x) (ha x) (hc x) hb
  refine ⟨⟨e, ?_⟩, he⟩
  have g : Generates (C.exterior c) (B.exterior c).sheets (fun x ↦ Wedge.map c (p x)) :=
    .of_surjective (p.exterior c).good (fun x ↦ Wedge.map_surjective (hp x))
  apply (((Generates.self (A.exterior a)).tensor g).equiv_iff (B.exterior b) e).mpr
  simp only [he]
  exact fun _ _ hs ↦ (B.wedgeMul hb).good ((i.exterior a).good hs.1) hs.2

/-- Determinant isomorphism associated to a short exact sequence. -/
def detExact : ((A.exterior a).tensor (C.exterior c)).Equiv (B.exterior b) :=
  (exists_detExact i p hi h hp ha hc hb).choose

lemma detExact_tmul (x : X.pt) (s : Wedge (R x) a (A x)) (t : Wedge (R x) c (B x)) :
    detExact i p hi h hp ha hc hb x (s ⊗ₜ[R x] Wedge.map c (p x) t) =
      Wedge.mul hb (Wedge.map a (i x) s) t :=
  (exists_detExact i p hi h hp ha hc hb).choose_spec x s t

end Exact

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

/-- Twisting is tensoring with a line bundle. -/
def tensorTwist (M : ModSh R) (L : LineBundle R) :
    (L.toMod.tensor M).Equiv (M.twist L) where
  stalk x := TensorProduct.lid (R x) (M x)
  good := (tensor_map_iff (M := L.toMod) (N := M) (P := M.twist L)
      (fun x ↦ (TensorProduct.lid (R x) (M x)).toLinearMap)).mpr
    (by
      simp only [LinearEquiv.coe_coe, TensorProduct.lid_tmul]
      exact Sheets.map₂_of_regAt fun _ _ _ ↦ LineBundle.RegAt.smul_twist (L := L) (M := M))

@[simp] lemma tensorTwist_stalk (M : ModSh R) (L : LineBundle R) (x : X) :
    M.tensorTwist L x = TensorProduct.lid (R x) (M x) := rfl

end ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {ι : Type*} [Fintype ι]

namespace LineBundle

variable [DecidableEq ι] {x : X} {U : Set X} {L K : ι → LineBundle R}

lemma regAt_det {A : Matrix ι ι R.Raw}
    (h : ∀ i j, (L i * K j).RegAt x (A i j)) :
    ((∏ i, L i) * (∏ j, K j)).RegAt x A.det := by
  rw [Matrix.det_apply]
  refine regAt_sum fun σ _ ↦ Sheets.RegAt.zsmul ?_ (σ.sign : ℤ)
  rw [← Equiv.prod_comp σ L, ← Finset.prod_mul_distrib]
  exact regAt_prod fun j _ ↦ h _ _

lemma regOn_det {A : Matrix ι ι R.Raw}
    (h : ∀ i j, (L i * K j).RegOn U (A i j)) :
    ((∏ i, L i) * (∏ j, K j)).RegOn U A.det :=
  fun _ hx ↦ regAt_det fun i j ↦ h i j hx

lemma reg_det {A : Matrix ι ι R.Raw}
    (h : ∀ i j, (L i * K j).Reg (A i j)) :
    ((∏ i, L i) * (∏ j, K j)).Reg A.det :=
  fun _ ↦ regAt_det fun i j ↦ h i j _

lemma regAt_det_stalk {A : ∀ y : X, Matrix ι ι (R y)}
    (h : ∀ i j, (L i * K j).RegAt x (fun y ↦ A y i j)) :
    ((∏ i, L i) * (∏ j, K j)).RegAt x (fun y ↦ (A y).det) := by
  let M : Matrix ι ι R.Raw := Matrix.of fun i j y ↦ A y i j
  have e : M.det = fun y ↦ (A y).det :=
    funext fun y ↦ (Pi.evalRingHom R y).map_det M
  rw [← e]
  exact regAt_det h

lemma regAt_det_stalk_col {A : ∀ y : X, Matrix ι ι (R y)}
    (h : ∀ i j, (L j).RegAt x (fun y ↦ A y i j)) :
    (∏ j, L j).RegAt x (fun y ↦ (A y).det) := by
  simpa using regAt_det_stalk (L := fun _ ↦ 1) (K := L) (A := A) (x := x)
    (fun i j ↦ by rw [one_mul]; exact h i j)

end LineBundle

namespace ModSh

section

variable (L : ι → LineBundle R) {n : ℕ} (e : ι ≃ Fin n)

lemma volume_pi_wedge (x : X) (v : Fin n → ι → R x) [DecidableEq ι] :
    Wedge.volume ((Pi.basisFun (R x) ι).reindex e) (Wedge.wedge (R x) n v) =
      (Matrix.of fun i j ↦ v (e i) j).det := by
  rw [Wedge.volume_wedge, Basis.det_reindex, Pi.basisFun_det]
  rfl

/-- Determinant of a sum of lines, using a chosen ordering. -/
def detPiLine :
    ((pi fun i ↦ (L i).toMod).exterior n).Equiv (∏ i, L i).toMod where
  stalk x := Wedge.volume ((Pi.basisFun (R x) ι).reindex e)
  good := (((pi fun i ↦ (L i).toMod).generates_wedge n).equiv_iff (∏ i, L i).toMod
    (fun x ↦ Wedge.volume ((Pi.basisFun (R x) ι).reindex e))).mpr (by
      classical
      simp -index only [volume_pi_wedge (R := R) e]
      exact Sheets.map_of_regAt fun _ _ h ↦ LineBundle.regAt_det_stalk_col fun i j ↦
        regAt_pi_iff.mp (regAt_pi_iff.mp h (e i)) j)

@[simp] lemma detPiLine_stalk (x : X) :
    Eq (detPiLine L e x) (Wedge.volume ((Pi.basisFun (R x) ι).reindex e)) := rfl

lemma detPiLine_wedge (x : X) (v : Fin n → ι → R x) [DecidableEq ι] :
    detPiLine L e x (Wedge.wedge (R x) n v) =
      (Matrix.of fun i j ↦ v (e i) j).det :=
  volume_pi_wedge ..

end

variable {κ : Type*} [Fintype κ] {C : ModSh R} {c : ℕ}

/-- Given a length-one resolution by sums of lines, the determinant
of the quotient is (up to iso) the alternating product of the lines.
Only stalkwise freeness of the prescribed rank is needed. -/
lemma det_quotient_lines
    {L : ι → LineBundle R} {K : κ → LineBundle R}
    (i : (pi fun j ↦ (L j).toMod).Hom (pi fun j ↦ (K j).toMod))
    (p : (pi fun j ↦ (K j).toMod).Hom C)
    (hi : ∀ x, Function.Injective (i x))
    (h : ∀ x, Function.Exact (i x) (p x))
    (hp : ∀ x, Function.Surjective (p x))
    (hc : ∀ x, Nonempty (Basis (Fin c) (R x) (C x)))
    (hb : Fintype.card ι + c = Fintype.card κ) :
    Nonempty ((C.exterior c).Equiv (((∏ j, L j)⁻¹ * ∏ j, K j).toMod)) := by
  let d := detExact i p hi h hp (fun x ↦
    ⟨(Pi.basisFun (R x) ι).reindex (Fintype.equivFin ι)⟩) hc hb
  let e := Equiv.trans ((C.exterior c).tensorTwist (∏ j, L j)).symm
    (((detPiLine L (Fintype.equivFin ι)).symm.tensor (.refl _)).trans
      (d.trans (detPiLine K (Fintype.equivFin κ))))
  have e' := e.twist (∏ j, L j)⁻¹
  rw [twist_twist, inv_mul_cancel, twist_one] at e'
  exact ⟨e'⟩

lemma zpow_sum {I G : Type*} [CommGroup G] (g : G) (s : Finset I) (f : I → ℤ) :
    g ^ (∑ i ∈ s, f i) = ∏ i ∈ s, g ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ h ih => rw [Finset.sum_insert h, Finset.prod_insert h, zpow_add, ih]

lemma det_quotient_powers
    {L : LineBundle R} {u : ι → ℤ} {v : κ → ℤ}
    (i : (pi fun j ↦ (L ^ u j).toMod).Hom (pi fun j ↦ (L ^ v j).toMod))
    (p : (pi fun j ↦ (L ^ v j).toMod).Hom C)
    (hi : ∀ x, Function.Injective (i x))
    (h : ∀ x, Function.Exact (i x) (p x))
    (hp : ∀ x, Function.Surjective (p x))
    (hc : ∀ x, Nonempty (Basis (Fin c) (R x) (C x)))
    (hb : Fintype.card ι + c = Fintype.card κ)
    {s : ℤ} (hs : (∑ j, v j) - (∑ j, u j) = s) :
    Nonempty ((C.exterior c).Equiv (L ^ s).toMod) := by
  rw [← hs, zpow_sub, mul_comm, zpow_sum, zpow_sum]
  exact det_quotient_lines i p hi h hp hc hb

end ModSh
end OAI.NumberTheory.Transcendence
