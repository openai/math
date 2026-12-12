module

public import OAI.NumberTheory.Transcendence.Deep.Et.Along
public import OAI.NumberTheory.Transcendence.Geo.Cx.FilteredColimit
public import OAI.NumberTheory.Transcendence.Geo.Limit.Defs
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-!
# Continuity for étale cell cohomology

Statement (`EtCellContinuous`), and a consequence:
`IsCart.finite_act_pullHet`, a form of Galois continuity.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Spread Cell

universe v

/-- Given a cell and a good tower of bases over its base, choose a
cartesian arrow to the cell for each base. Étale cohomology at the apex of
this system is the filtered colimit of the étale cohomologies of the stages.
-/
class EtCellContinuous : Prop where
  continuity {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good]
    {T : Scheme.{0}} (u : ∀ i, S.obj i ⟶ T)
    (w : ∀ ⦃i j⦄ (e : i ≤ j), S.map e ≫ u i = u j)
    {A : Cell (SFT T)} {B : Cell (SFT (S.obj ⊤))}
    {b : Along B A (u ⊤)} (hb : b.IsCart)
    {X : ∀ i : Stage I, Cell (SFT (S.obj i))}
    (f : ∀ i : Stage I, Along (X i) A (u i)) (hf : ∀ i, (f i).IsCart)
    (M : Type v) [AddCommGroup M] :
    Cx.IsHColim
      (fun i j e => ((hf i).lift (f j) _ (w e)).pullCet M)
      (fun i => ((hf i).lift b _ (w le_top)).pullCet M)

namespace EtCellContinuous

variable {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] [EtCellContinuous.{v}]
    {T : Scheme.{0}} (u : ∀ i, S.obj i ⟶ T)
    (w : ∀ ⦃i j⦄ (e : i ≤ j), S.map e ≫ u i = u j)
    {A : Cell (SFT T)} {B : Cell (SFT (S.obj ⊤))}
    {b : Along B A (u ⊤)} (hb : b.IsCart)
    {X : ∀ i : Stage I, Cell (SFT (S.obj i))}
    (f : ∀ i : Stage I, Along (X i) A (u i)) (hf : ∀ i, (f i).IsCart)

include w hb

lemma pullHet (R : Type v) [Ring R] (n : ℤ) :
    IsDirectLimit
      (fun i j e => ⇑(((hf i).lift (f j) _ (w e)).pullHet R n))
      (fun i => ⇑(((hf i).lift b _ (w le_top)).pullHet R n)) :=
  continuity S u w hb f hf R n

variable {R : Type v} [Ring R] {n : ℤ}

lemma surj (x : B.Het R n) :
    ∃ (i : Stage I) (y : (A.bch (u i)).Het R n),
      ((isCart_bc A (u i)).lift b _ (w le_top)).pullHet R n y = x :=
  (pullHet S u w hb (fun i => A.bc (u i)) (fun i => isCart_bc A (u i)) R n).surj x

include hf in
lemma eq_stage {x y : A.Het R n} (e : b.pullHet R n x = b.pullHet R n y) :
    ∃ i, (f i).pullHet R n x = (f i).pullHet R n y := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Stage I))
  obtain ⟨j,h,d⟩ := (pullHet S u w hb f hf R n).eq
    (x := (f i).pullHet R n x) (y := (f i).pullHet R n y) (by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← Along.pullHet_comp' _ _ _ _ (w le_top), Along.IsCart.lift_comp']
      exact e)
  refine ⟨j, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← Along.pullHet_comp' _ _ _ _ (w h), Along.IsCart.lift_comp'] at d
  exact d

lemma eq_bc {x y : A.Het R n} (e : b.pullHet R n x = b.pullHet R n y) :
    ∃ i : Stage I, (A.bc (u i)).pullHet R n x = (A.bc (u i)).pullHet R n y :=
  eq_stage S u w hb _ (fun _ => isCart_bc ..) e

lemma fixed (x : B.Het R n) :
    ∃ i : Stage I, ∀ (σ : S.obj ⊤ ⟶ S.obj ⊤) (h : σ ≫ u ⊤ = u ⊤),
      σ ≫ S.map (le_top : i.val ≤ ⊤) = S.map le_top →
        (hb.act σ h).pullHet R n x = x := by
  obtain ⟨i,y,rfl⟩ := surj S u w hb x
  refine ⟨i, fun σ h e => ?_⟩
  rw [← LinearMap.comp_apply, ← Along.pullHet_comp' _ _ _ _ e]
  refine congrArg (fun l : Along _ _ _ => l.pullHet R n y) ?_
  exact (isCart_bc A (u i)).hom_ext (by simp)

omit hb in
lemma fixed' {v : S.obj ⊤ ⟶ T} (he : u ⊤ = v)
    {b : Along B A v} (hb : b.IsCart) (x : B.Het R n) :
    ∃ i : Stage I, ∀ (σ : S.obj ⊤ ⟶ S.obj ⊤) (h : σ ≫ v = v),
      σ ≫ S.map (le_top : i.val ≤ ⊤) = S.map le_top →
        (hb.act σ h).pullHet R n x = x := by
  subst v
  exact fixed S u w hb x

end EtCellContinuous

/-- In particular, for Galois action, fixing a finite set suffices to
fix the class. No algebraicity or finiteness assumptions on coefficients. -/
lemma Cell.Along.IsCart.finite_act_pullHet
    [EtCellContinuous.{v}]
    {K L : Type} [CommRing K] [CommRing L]
    {u : Sp L ⟶ Sp K} {A : Cell (SFT (Sp K))} {B : Cell (SFT (Sp L))}
    {f : Along B A u} (hf : f.IsCart)
    {R : Type v} [Ring R] {n : ℤ} (x : B.Het R n) :
    ∃ s : Finset L, ∀ (σ : L →+* L) (h : Sp.map σ ≫ u = u),
      (∀ a ∈ s, σ a = a) → (hf.act (Sp.map σ) h).pullHet R n x = x := by
  classical
  let := (Sp.pre u).toAlgebra
  let S := (RingTower.fg K L).spec
  let D := Algebra.adjoin K ((∅ : Finset L) : Set L)
  let g : S.obj ⊥ ⟶ Sp K := Sp.map (algebraMap K D)
  have e : S.map (bot_le (a := ⊤)) ≫ g = u := by
    change Sp.map D.val.toRingHom ≫ Sp.map (algebraMap K D) = u
    rw [← Sp.map_comp]
    exact Sp.map_pre u
  obtain ⟨⟨i,hi⟩,k⟩ := EtCellContinuous.fixed' S
    (fun _ => S.map bot_le ≫ g) (fun _ _ a => S.map_comp_assoc bot_le a _) e hf x
  lift i to Finset L using hi
  refine ⟨i, fun σ h ha => k _ h ?_⟩
  let E := Algebra.adjoin K (i : Set L)
  change Sp.map σ ≫ Sp.map E.val.toRingHom = Sp.map E.val.toRingHom
  rw [← Sp.map_comp]
  refine congrArg Sp.map (RingHom.ext ?_)
  rintro ⟨v,hv⟩
  change σ v = v
  induction hv using Algebra.adjoin_induction with
  | mem v hv => exact ha v hv
  | algebraMap a =>
    have r : σ.comp (Sp.pre u) = Sp.pre u := by
      rw [← Sp.pre_map (σ.comp _), Sp.map_comp, Sp.map_pre, h]
    exact DFunLike.congr_fun r a
  | add _ _ _ _ a b => rw [map_add, a, b]
  | mul _ _ _ _ a b => rw [map_mul, a, b]

end OAI.NumberTheory.Transcendence
