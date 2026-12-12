module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalComparison
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Cotangent

/-! # Exact sequence of smooth differentials; canonical comparison formulas -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

open Module

private lemma exact_of_basis {R M N P ι κ : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    {u : M →ₗ[R] N} {v : N →ₗ[R] P}
    (a : Basis ι R M) (b : Basis κ R P) (c : Basis (ι ⊕ κ) R N)
    (hu : ∀ i, u (a i) = c (.inl i))
    (hz : ∀ i, v (c (.inl i)) = 0)
    (hv : ∀ j, v (c (.inr j)) = b j) :
    Function.Injective u ∧ Function.Exact u v ∧ Function.Surjective v := by
  let e := c.equiv (a.prod b) (Equiv.refl _)
  have h₁ : e.toLinearMap.comp u = LinearMap.inl R M P := a.ext fun i => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hu, Basis.equiv_apply, Basis.prod_apply]
    rfl
  have h₂ : v = (LinearMap.snd R M P).comp e.toLinearMap := c.ext fun i => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply, Basis.prod_apply]
    cases i with
    | inl i => exact hz _
    | inr j => exact hv _
  have hx (x : M) : e (u x) = (x, 0) := DFunLike.congr_fun h₁ x
  have hy (y : N) : v y = (e y).2 := DFunLike.congr_fun h₂ y
  refine ⟨fun x x' h => congrArg Prod.fst ((hx x).symm.trans
    ((congrArg e h).trans (hx x'))), fun y => ?_, fun z => ?_⟩
  · rw [hy]
    exact ⟨fun h => ⟨(e y).1, e.injective ((hx _).trans <| Prod.ext rfl h.symm)⟩, by
      rintro ⟨x, rfl⟩; rw [hx]⟩
  · exact ⟨e.symm (0, z), by rw [hy, e.apply_symm_apply]⟩

variable {X Y S T : Scheme.{0}}

def _root_.OAI.NumberTheory.Transcendence.ModSh.Map.homId {M N : ModSh X.𝒪}
    (u : ModSh.Map (Scheme.Hom.map𝒪 (𝟙 X)) M N) : M.Hom N where
  stalk x :=
    { toFun := u x
      map_add' := map_add _
      map_smul' := fun a b =>
        ((u.stalkOs x).map_smulₛₗ a b).trans
          (congrArg (· • u.stalkOs x b) (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a)) }
  good := Sheets.map_iff_regAt.mpr fun _ _ h => u.regAt h

namespace cotangent

variable (f : X ⟶ S) (g : S ⟶ T)

def towerLeft :
    (f.map𝒪.pullMod (cotangent g)).Hom (cotangent (f ≫ g)) :=
  (f.map𝒪.isBC_unitMod (cotangent g)).lift (mapOver rfl)

def towerRight : (cotangent (f ≫ g)).Hom (cotangent f) :=
  (mapSquare (Category.id_comp (f ≫ g))).homId

lemma towerRight_dx (x : X) (a : X.Os x) :
    towerRight f g x (dx (f ≫ g) x a) = dx f x a :=
  (mapSquare_dx (Category.id_comp (f ≫ g)) x a).trans
    (congrArg (dx f x) (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a))

lemma tower_exact [Smooth f] [Smooth g] (x : X) :
    Function.Injective (towerLeft f g x) ∧
    Function.Exact (towerLeft f g x) (towerRight f g x) ∧
    Function.Surjective (towerRight f g x) := by
  obtain ⟨z, h⟩ := (f.smoothAt x).exists_chart
  obtain ⟨t, k⟩ := (g.smoothAt (f x)).exists_chart
  have bc : IsBC (f.mapOs x) ((f.map𝒪.unitMod (cotangent g)).stalkOs x) :=
    f.map𝒪.isBC_unitMod _ _
  refine exact_of_basis (R := X.Os x) (bc.basis (basis k)) (basis h)
    (basis (h.comp k)) (fun i => ?_) (fun i => ?_) (fun j => ?_)
  · rw [bc.basis_apply, basis_apply, basis_apply]
    exact ((f.map𝒪.isBC_unitMod (cotangent g)).lift_apply
      (mapOver (p := f) (f := g) rfl) x _).trans (mapOver_dx rfl _ _)
  · rw [basis_apply, towerRight_dx]
    exact dx_rel f x (t i)
  · rw [basis_apply, basis_apply, towerRight_dx]
    rfl

end cotangent

open cotangent

variable {f : X ⟶ S} [Smooth f]

lemma canonical_baseChange {p : Y ⟶ X} {q : T ⟶ S}
    {g : Y ⟶ T} (sq : IsPullback p g f q) (hf : ConstRdim f) :
    (canonical g).Isomorphic (p.lineMap (canonical f)) :=
  have ⟨_, e⟩ := hf
  (isBC_mapSquare sq).detLine (vb e)

lemma canonical_precomp (p : Y ⟶ X) [Etale p] (hf : ConstRdim f) :
    (canonical (p ≫ f)).Isomorphic (p.lineMap (canonical f)) :=
  have ⟨_, e⟩ := hf
  (isBC_mapOver rfl).detLine (vb e)

lemma canonical_comp {g : S ⟶ T} [Smooth g] (hf : ConstRdim f) (hg : ConstRdim g) :
    (canonical (f ≫ g)).Isomorphic (canonical f * f.lineMap (canonical g)) := by
  obtain ⟨m, e⟩ := hf
  obtain ⟨n, d⟩ := hg
  have t := tower_exact f g
  have e' (x : X) : (f ≫ g).rdim x = n + m := by rw [f.rdim_comp, e, d, add_comm]
  rw [mul_comm]
  exact (ModSh.detLine_exact _ _ (fun x => (t x).1) (fun x => (t x).2.1) (fun x => (t x).2.2)
    ((vb d).pull f) (vb e') (vb e) rfl).trans (((vb d).detLine_pull f).mul (.refl _))

lemma canonical_etale (f : X ⟶ S) [Etale f] : (canonical f).Isomorphic 1 :=
  ModSh.detLine_zero_rank (vb f.rdim_of_etale)

end OAI.NumberTheory.Vojta.Geometry
