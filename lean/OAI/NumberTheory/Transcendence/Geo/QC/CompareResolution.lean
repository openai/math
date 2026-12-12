module

public import OAI.NumberTheory.Transcendence.Geo.QC.Projective
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
import Mathlib.Algebra.FiveLemma

/-!
# Comparison devissage via resolutions

* Flat pullback exactness.
* If a line bundle has the resolution property for coherent sheaves
  (all quotients of finite sums of powers), to prove comparison it
  suffices to check it on the line powers and bound both sides.
* Comparison also descends to closed subspaces given a compatible
  square.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

namespace ModSh

section
variable {S T : Site} {R : RingSh S} {P : RingSh T} {f : Geom T S}
  {φ : RingSh.Map f R P}

lemma ShortExact.baseChange {M : ModSh R} {N : ModSh R} {L : ModSh R}
    {M' : ModSh P} {N' : ModSh P} {L' : ModSh P}
    {i : M.Hom N} {p : N.Hom L} (e : ShortExact i p)
    (flat : ∀ y, (φ y).Flat)
    {u : Map φ M M'} {v : Map φ N N'} {w : Map φ L L'}
    (hu : u.IsBC) (hv : v.IsBC) (hw : w.IsBC) :
    ShortExact (hu.baseChange v i) (hv.baseChange w p) where
  inj y := IsBC.map_injective _ _ (hu y) (hv y)
    (hu.baseChange_apply _ _ y) (e.inj _) (flat y)
  exact y := IsBC.map_exact_or _ _ _ _ (hu y) (hv y) (hw y)
    (hu.baseChange_apply _ _ y) (hv.baseChange_apply _ _ y) (e.exact _) (.inl (e.surj _))
  surj y := IsBC.map_surjective _ _ (hw y) (hv.baseChange_apply _ _ y) (e.surj _)

variable {A B : Type*} [CommRing A] [CommRing B]

def Compares (α : A →+* R.Sections) (β : B →+* P.Sections) (σ : A →+* B)
    {M : ModSh R} {N : ModSh P} (u : Map φ M N) (i : ℤ) : Prop :=
  letI := M.scalar α
  letI := N.scalar β
  IsBC σ (u.H i)

variable {α : A →+* R.Sections} {β : B →+* P.Sections} {σ : A →+* B}
variable {ι : Type*} [Finite ι] {D : ι → ModSh R} {E : ι → ModSh P}
  {u : ∀ j, Map φ (D j) (E j)}

lemma compares_pi {i : ℤ} (h : ∀ j, Compares α β σ (u j) i) :
    Compares α β σ (Map.piMap u) i := by
  let := fun j => (D j).scalar α
  let := fun j => (E j).scalar β
  let := (pi D).scalar α
  let := (pi E).scalar β
  exact (IsBC.iff_equiv_square (g := fun x j => (u j).H i (x j))
    (piHLinear D α i) (piHLinear E β i)
    (fun x => funext (piMap_H u i x))).mpr (IsBC.pi h)

lemma isBC_piMap (h : ∀ j, (u j).IsBC) : (Map.piMap u).IsBC :=
  fun y => IsBC.pi (fun j => h j y)


open TensorProduct

variable {M : ModSh R} {M' : ModSh P}

def extendH (over : φ.LiesOver σ α β) (a : Map φ M M') (i : ℤ) :
    letI := M.scalar α
    letI := M'.scalar β
    letI := σ.toAlgebra
    B ⊗[A] M.H i →ₗ[B] M'.H i :=
  letI := M.scalar α
  letI := M'.scalar β
  letI := σ.toAlgebra
  (IsBC.tensor ..).lift (a.HLinear over i)

lemma compares_iff (over : φ.LiesOver σ α β) {a : Map φ M M'} {i : ℤ} :
    Compares α β σ a i ↔ Bijective (extendH over a i) :=
  letI := M.scalar α
  letI := M'.scalar β
  letI := σ.toAlgebra
  (IsBC.tensor ..).iff_lift_bijective (a.HLinear over i)


variable {N : ModSh R} {L : ModSh R} {N' : ModSh P} {L' : ModSh P}

lemma extendH_square (over : φ.LiesOver σ α β) {a : Map φ M M'} {b : Map φ N N'} {i j : ℤ} :
    letI := M.scalar α
    letI := M'.scalar β
    letI := N.scalar α
    letI := N'.scalar β
    letI := σ.toAlgebra
    ∀ (f : M.H i →ₗ[A] N.H j) (g : M'.H i →ₗ[B] N'.H j),
      (∀ x, g (a.H i x) = b.H j (f x)) →
      g ∘ₗ extendH over a i = extendH over b j ∘ₗ (f.baseChange B) := by
  let := M.scalar α
  let := M'.scalar β
  let := N.scalar α
  let := N'.scalar β
  let := σ.toAlgebra
  intro f g e
  apply (IsBC.tensor A B (M.H i)).ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mk_apply, LinearMap.baseChange_tmul]
  simpa only [extendH, ← mk_apply, IsBC.lift_apply] using! e x


lemma ShortExact.compare_step {i : M.Hom N} {p : N.Hom L} (e : ShortExact i p)
    (over : φ.LiesOver σ α β) (fl : σ.Flat) (st : ∀ y, (φ y).Flat)
    {a : Map φ M M'} {b : Map φ N N'} {c : Map φ L L'}
    (ha : a.IsBC) (hb : b.IsBC) (hc : c.IsBC)
    (n : ℤ) (ca : Compares α β σ a (n+1))
    (cb : ∀ k, Compares α β σ b k) :
    Surjective (extendH over c n) ∧
    (Surjective (extendH over a n) → Injective (extendH over c n)) := by
  let := M.scalar α
  let := N.scalar α
  let := L.scalar α
  let := M'.scalar β
  let := N'.scalar β
  let := L'.scalar β
  let := σ.toAlgebra
  have : Module.Flat A B := fl
  let i' := ha.baseChange b i
  let p' := hb.baseChange c p
  have e' : ShortExact i' p' := e.baseChange st ha hb hc
  have m := e.mapsArrow e' a b c
    (by ext; exact ha.baseChange_apply ..)
    (by ext; exact hb.baseChange_apply ..)
  have h₁ k := extendH_square over (a := a) (b := b) (i.HLinear α k) (i'.HLinear β k)
    (DFunLike.congr_fun (m.comm_f k))
  have h₂ := extendH_square over (a := b) (b := c) (p.HLinear α n) (p'.HLinear β n)
    (DFunLike.congr_fun (m.comm_g n))

  have h₃ := extendH_square over (a := c) (b := a) (i := n)
    (e.connLinear α rfl) (e'.connLinear β rfl)
    (DFunLike.congr_fun (m.comm_δ rfl))
  rw [compares_iff over] at ca
  simp only [compares_iff over] at cb
  exact ⟨LinearMap.surjective_of_surjective_of_surjective_of_injective
    _ _ _ _ _ _ _ _ _ _ h₂ h₃ (h₁ _)
    (Module.Flat.lTensor_exact B (e.les.left rfl))
    (e'.les.right rfl) (e'.les.left rfl)
    (cb _).2 ca.2 (cb _).1,
    fun surj => LinearMap.injective_of_surjective_of_injective_of_injective
    _ _ _ _ _ _ _ _ _ _ (h₁ _) h₂ h₃
    (Module.Flat.lTensor_exact B (e.les.mid _))
    (Module.Flat.lTensor_exact B (e.les.right rfl))
    (e'.les.mid _) surj (cb _).1 ca.1⟩

end
end ModSh

namespace QC
open ModSh

variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B}

theorem comparison_of_ample
    {X : Scheme.{0}} [IsLocallyNoetherian X] {L : X.Line}
    {T : Site.{0}} {R : RingSh.{0,0} T}
    {f : Geom T (TopSite X)} {φ : RingSh.Map f X.𝒪 R}
    {α : A →+* X.𝒪.Sections} {β : B →+* R.Sections}
    (over : φ.LiesOver σ α β) (fl : σ.Flat) (st : ∀ y, (φ y).Flat)
    (ample : L.IsAmple) (base : ∀ d : ℤ, ∃ (N : ModSh.{0,0,0} R)
        (u : Map φ (L.powMod d) N), u.IsBC ∧ ∀ i, Compares α β σ u i)
    (b : ℤ)
    (high : ∀ (M : ModSh.{0,0,0} X.𝒪) (N : ModSh.{0,0,0} R)
        (u : Map φ M N), M.FP → u.IsBC → ∀ i ≥ b,
        Subsingleton (M.H i) ∧ Subsingleton (N.H i)) :
    FlatComparison.{0,0} σ φ α β ModSh.FP := by
  let All (P : ∀ (M : ModSh.{0,0,0} X.𝒪) (N : ModSh.{0,0,0} R),
      Map φ M N → Prop) :=
    ∀ M N (u : Map φ M N), M.FP → u.IsBC → P M N u
  suffices ok : ∀ i, All (fun _ _ u => Compares α β σ u i) from
    ⟨fl, over, fun u hm hu i => ok i _ _ u hm hu⟩
  intro i
  induction i using descend b with
  | h i hi =>
    intro M N u hm hu
    obtain ⟨_,_⟩ := high M N u hm hu i hi
    let := M.scalar α
    let := N.scalar β
    exact IsBC.of_subsingleton _ _
  | s i ih =>
    let surj := All (fun _ _ u => Surjective (extendH over u i))
    suffices both : All (fun _ _ u => Surjective (extendH over u i) ∧
        (surj → Injective (extendH over u i))) by
      have hs : surj := fun _ _ u hm hu => (both _ _ u hm hu).1
      exact fun _ _ u hm hu => (compares_iff over).mpr
        ⟨(both _ _ u hm hu).2 hs, hs _ _ u hm hu⟩
    intro M N u hm hu
    obtain ⟨d,n,K,j,p,e,hk⟩ := ample.resolution_step hm
    obtain ⟨E,v,hv,ok⟩ := base d
    have s := e.compare_step over fl st (φ.isBC_unitMod K)
      (isBC_piMap (u := fun _ => v) (fun _ => hv)) hu i
      (ih _ _ _ hk (φ.isBC_unitMod K))
      (fun k => compares_pi (fun _ => ok k))
    exact ⟨s.1, fun hs => s.2 (hs _ _ _ hk (φ.isBC_unitMod K))⟩


theorem comparison_of_closed
    {X Z : Scheme.{0}} {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
    {R : RingSh.{0,0} (TopSite Y)} {S : RingSh.{0,0} (TopSite W)}
    [IsLocallyNoetherian X]
    {π : X ⟶ Sp A} {π' : Z ⟶ Sp A}
    {f : C(Y, X)} {g : C(W, Z)} {i : Z ⟶ X} [IsClosedImmersion i]
    {j : C(W, Y)}
    {φ : RingSh.Map (TopSite.map f) X.𝒪 R}
    {ψ : RingSh.Map (TopSite.map g) Z.𝒪 S}
    {τ : RingSh.Map (TopSite.map j) R S}
    {β : B →+* R.Sections} {β' : B →+* S.Sections}
    (sq : ClosedSquare φ i.map𝒪 τ ψ)
    (e : i ≫ π = π') (e' : τ.sections.comp β = β')
    (h : FlatComparison.{0,0} σ φ π.spSections β ModSh.FP) :
    FlatComparison.{0,0} σ ψ π'.spSections β' ModSh.FP := by
  have ea : i.map𝒪.LiesOver (RingHom.id _) π.spSections π'.spSections := by
    subst π'; exact (i.comp_spSections π).symm
  have eb : τ.LiesOver (RingHom.id _) β β' := e'
  refine ⟨h.flat, RingSh.Map.liesOver_of_stalk (fun p a => ?_), ?_⟩
  · erw [← eb.stalk p (σ a), ← ea.stalk _ a, ← h.over.stalk _ a]
    exact congrFun (sq.raw (fun x => π.spSections a x ())).symm p

  intro M N v hm hv n
  let c := i.map𝒪.counitMod M
  let d := τ.counitMod N
  have hc : c.IsPush := i.map𝒪.isPush_counitMod M
  have hd : d.IsPush := τ.isPush_counitMod N
  obtain ⟨u,hu,w⟩ := sq.exists_bc hc hd hv
  let := M.scalar π'.spSections
  let := N.scalar β'
  let := (i.map𝒪.pushMod M).scalar π.spSections
  let := (τ.pushMod N).scalar β
  have wH := (d.comp u).H_congr (v.comp c) sq.geo.symm w n
  rw [Map.comp_H, Map.comp_H] at wH
  exact (IsBC.iff_equiv_square (f := u.H n) (g := v.H n)
    (.ofBijective (c.HLinear ea n) (hc.bijective_H_closed sq.left n))
    (.ofBijective (d.HLinear eb n) (hd.bijective_H_closed sq.right n))
    (fun x => DFunLike.congr_fun wH x)).mp
    (h.module u (hm.pushMod i) hu n)

end QC
end OAI.NumberTheory.Transcendence
