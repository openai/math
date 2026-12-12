module

public import OAI.NumberTheory.Transcendence.Geo.PD.MixedDiag
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveGeometry
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkBetti
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite

/-! # Curve duality for complementary markings -/

@[expose] public section
noncomputable section

open Function Module
open scoped TensorProduct

namespace TensorProduct
variable {K A B A' B' A₀ B₀ : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
  [AddCommGroup A₀] [Module K A₀] [AddCommGroup B₀] [Module K B₀]

lemma sliceL_square {t : A ⊗[K] B} {t' : A' ⊗[K] B'}
    {p : A →ₗ[K] A'} {r : B' →ₗ[K] B}
    (h : map p LinearMap.id t = map LinearMap.id r t') (x : Dual K A') :
    sliceL t (p.dualMap x) = r (sliceL t' x) := by
  have e := congrArg (fun z => sliceL z x) h
  rw [sliceL_map, sliceL_map] at e
  exact e

lemma IsPerfect.neg {t : A ⊗[K] B} (h : IsPerfect t) : IsPerfect (-t) := by
  unfold IsPerfect; rw [map_neg]
  exact neg_bijective.comp h.bijective_sliceL

lemma inj_of_surj {t : A ⊗[K] B} {t' : A' ⊗[K] B'}
    {p : A →ₗ[K] A'} {r : B' →ₗ[K] B}
    (ht : IsPerfect t) (ht' : IsPerfect t')
    (h : map p LinearMap.id t = map LinearMap.id r t')
    (hr : Surjective r) : Injective p := by
  rw [← LinearMap.dualMap_surjective_iff]
  intro x
  obtain ⟨y,hy⟩ := hr (sliceL t x)
  obtain ⟨z,rfl⟩ := ht'.bijective_sliceL.2 y
  exact ⟨z, ht.bijective_sliceL.1 ((sliceL_square h z).trans hy)⟩

lemma isPerfect_of_mix {t : A ⊗[K] B} {u : A' ⊗[K] B₀} {v : A₀ ⊗[K] B'}
    {p : A →ₗ[K] A'} {q : B →ₗ[K] B'} {s : A₀ →ₗ[K] A} {r : B₀ →ₗ[K] B}
    (hu : IsPerfect u) (hv : IsPerfect v)
    (hp : map p LinearMap.id t = map LinearMap.id r u)
    (hq : map s LinearMap.id v = map LinearMap.id q t)
    (hs : Injective s) (hr : Injective r)
    (hA : p.ker ≤ s.range) (hB : q.ker ≤ r.range) :
    IsPerfect t := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he : s.dualMap x = 0 := by
      apply hv.bijective_sliceL.1
      rw [sliceL_square hq, hx, map_zero, map_zero]
    have hrange : x ∈ p.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      rw [Submodule.mem_dualAnnihilator]
      intro a ha
      obtain ⟨y,rfl⟩ := hA ha
      exact DFunLike.congr_fun he y
    obtain ⟨z,rfl⟩ := hrange
    have hz : z = 0 := by
      apply hu.bijective_sliceL.1
      apply hr
      rw [← sliceL_square hp, hx, map_zero, map_zero]
    rw [hz, map_zero]
  · intro b
    obtain ⟨x,hx⟩ := hv.bijective_sliceL.2 (q b)
    obtain ⟨y,rfl⟩ := LinearMap.dualMap_surjective_of_injective hs x
    rw [sliceL_square hq] at hx
    obtain ⟨b₀,hb₀⟩ := hB (show sliceL t y - b ∈ q.ker by
      rw [LinearMap.mem_ker, map_sub, hx, sub_self])
    obtain ⟨z,rfl⟩ := hu.bijective_sliceL.2 b₀
    exact ⟨y - p.dualMap z, by rw [map_sub, sliceL_square hp, hb₀, sub_sub_cancel]⟩

end TensorProduct

open AlgebraicGeometry CategoryTheory SFT

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell

variable [KunB] {X U V : SchFT qbar} {I J : Type} [Finite I] [Finite J]
  {j : U ⟶ X} {k : V ⟶ X}

local notation "incQ" => algebraMap qbar ℂ
local notation "mk" => markObj (Sp qbar)
local notation "pb" => pullB qfiber ℚ 1
omit [KunB] in
lemma oneoneCurve : (1:ℤ)+1 = 2*↑(1:ℕ) := rfl

lemma IsCompactCurve.exists_isDiagonal [DiagPerfect] (x : IsCompactCurve X) :
    ∃ θ, IsDiagonal (s := (algebraMap qbar ℂ)) (X := X) (d := 1) θ := by
  have := x.smooth; have := x.projective
  have := IsProjective.isProper X.π
  exact DiagPerfect.exists_isDiagonal _ _ _ x.dim

lemma injective_pull_curve {d : mk I ⟶ X} (p : TruePair d j)
    {θ} (hθ : IsDiagonal (s := incQ) (X := X) (d := 1) θ) :
    Injective (pb (singleMap j)) :=
  TensorProduct.inj_of_surj (ht := hθ.abs oneoneCurve) (ht' := hθ.rel p oneoneCurve)
    (h := (kun_diagRel_abs p θ oneoneCurve).symm)
    (hr := surjective_forgetB _ _ _ one_ne_zero)

omit [KunB] in
lemma ker_forget_le_push (f : mk I ⟶ U) (j : U ⟶ X) :
    (pb (inCone (singleMap f))).ker ≤ (pb (pairPush f j)).range := by
  intro x hx
  obtain ⟨y,rfl⟩ := (exact_markδ_forgetB qfiber ℚ f x).mp hx
  refine ⟨markδ qfiber ℚ (f ≫ j) y, ?_⟩
  rw [pairPush, pull_markδ _ _ _ _ (markReindex_id (S := Sp qbar) (ι := I))]
  rfl

lemma perfect_diagMix [HBFinite]
    [PathConnectedSpace (U.pt qfiber)] [PathConnectedSpace (V.pt qfiber)]
    {f : mk I ⟶ U} {g : mk J ⟶ V}
    (p : TruePair (g ≫ k) j) (q : TruePair (f ≫ j) k)
    {θ} (hθ : IsDiagonal (s := incQ) (X := X) (d := 1) θ) :
    TensorProduct.IsPerfect (kunPull θ (diagMix p q) oneoneCurve) := by
  refine TensorProduct.isPerfect_of_mix (hθ.rel p oneoneCurve)
    (hθ.rel q oneoneCurve).comm.neg (kun_diagMix_rel p q θ oneoneCurve) ?_ ?_ ?_
    (ker_forget_le_push f j) (ker_forget_le_push g k)
  · rw [kun_diagMix_swap p q hθ.swap, mul_one, Cx.sign_one, neg_smul, one_smul,
      map_neg, map_neg, TensorProduct.map_comm, TensorProduct.map_comm, kun_diagMix_rel]
  · exact injective_pull_mark _ _ _ (Category.id_comp _) markReindex_id surjective_id
      (injective_pull_curve p hθ)
  · exact injective_pull_mark _ _ _ (Category.id_comp _) markReindex_id surjective_id
      (injective_pull_curve q hθ)

lemma IsCurveCap.injective_pull [DiagPerfect]
    {d : I → (base (Sp qbar) ⟶ X)}
    (h : IsCurveCap d j) : Injective (pb (singleMap j)) := by
  obtain ⟨θ,hθ⟩ := h.compact.exists_isDiagonal
  exact injective_pull_curve h.pair hθ

omit [KunB] in
lemma IsCurveCap.complement_pairs [QConnectivity] [QDimension]
    {d : I → (base (Sp qbar) ⟶ X)} (h : IsCurveCap d j)
    {u : J → (base (Sp qbar) ⟶ U)} (inj : Injective u) :
    ∃ (V : SchFT qbar) (k : V ⟶ X) (v : I → (base (Sp qbar) ⟶ V)),
      IsCurve V ∧ IsQuasiProjective V.π ∧
      TruePair (markMap v ≫ k) j ∧ TruePair (markMap u ≫ j) k := by
  obtain ⟨V,k,v,h',_,e⟩ := h.complement inj
  simp only [markMap_comp]
  exact ⟨V, k, v, h'.curve, h'.qp, by rw [funext e]; exact h.pair, h'.pair⟩

end OAI.NumberTheory.Transcendence.MixedTate
