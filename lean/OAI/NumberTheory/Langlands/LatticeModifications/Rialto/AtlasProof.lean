module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Casting
public import OAI.NumberTheory.Langlands.IsBCBasis
public import OAI.NumberTheory.Langlands.IsBC.Ker
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
public import OAI.NumberTheory.Langlands.AG.SpaceNear
public import OAI.NumberTheory.Langlands.HasRank.Spanning

/-!
# Atlas of a marked palace

`Palace.gridded` constructs an affine parametrization hitting all local
points, for a tower of projective bundles over a PID. Applied also to
the composite into Cast and using Quillen–Suslin to lift this to a Pose,
this settles AtlasAPI.

For one PB step: pull back along the chart-so-far; bundle trivial by
Quillen–Suslin; use the following row parametrization to supply a universal
point.

## Row parametrization of rank-one quotients over local rings

[1 - u·v : u]
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k]

open Module

namespace Plaid

variable {A B M N : Type} [CommRing A] [CommRing B]
  [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
  {r : ℕ}

abbrev Slots (r : ℕ) := Fin r ⊕ Fin r

def score (x : Slots r → A) : Fin (r+1) → A :=
  Fin.cons (1 - ∑ i, x (.inr i) * x (.inl i)) (fun i => x (.inl i))

variable (b : Basis (Fin (r+1)) A M)

def tune (x : Slots r → A) : M →ₗ[A] A := b.constr A (score x)

lemma tune_apply (x : Slots r → A) (i) : tune b x (b i) = score x i := by
  simp [tune]

lemma tune_surj (x : Slots r → A) : Function.Surjective (tune b x) := by
  intro a
  refine ⟨a • (b 0 + ∑ i, x (.inr i) • b i.succ), ?_⟩
  simp [tune_apply, score]
  rw [← mul_add, sub_add_cancel, mul_one]

def beat (x : Slots r → A) : QuotientPoint A M 1 :=
  ⟨(tune b x).ker, (HasRank.self A).equiv
    ((tune b x).quotKerEquivOfSurjective (tune_surj b x)).symm⟩

lemma beat_map (c : Basis (Fin (r+1)) B N)
    {σ : A →+* B} {f : M →ₛₗ[σ] N} (hf : IsBC f) (he : ∀ i, f (b i) = c i)
    (x : Slots r → A) : (beat b x).map hf = beat c (σ ∘ x) := by
  have h : (tune c (σ ∘ x)).comp f = σ.toSemilinearMap.comp (tune b x) := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he, tune_apply, tune_apply]
    change _ = σ _
    cases i using Fin.cases <;> simp [score]
  exact QuotientPoint.ext
    (hf.spanMap_ker (IsBC.ringHom σ) (LinearMap.congr_fun h) (tune_surj b x))

end Plaid

open Plaid

lemma local_line {X : Space k} {A : CommAlgCat.{0} k} (L : QC.Line X) (x : X A)
    {I : Type} (v : I → L.sheaf.obj x) (h : Submodule.span A (Set.range v) = ⊤) :
    ZLocal A fun φ => ∃ i, L.IsFrame (L.sheaf.map φ rfl (v i)) := by
  intro p
  have hit : ∃ (d : L.sheaf.obj x →ₗ[A] A) (i : I), d (v i) ∉ p.asIdeal := by
    by_contra! he
    have : (1 : A) ∈ p.asIdeal := by
      refine L.pair_induction_one x (· ∈ p.asIdeal) (fun d m => ?_) (fun _ _ => add_mem)
      have : (⊤ : Submodule A (L.sheaf.obj x)) ≤ Submodule.comap d p.asIdeal :=
        h ▸ Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact he d i)
      exact this trivial
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  obtain ⟨d,i,hd⟩ := hit
  exact ⟨_, hd, fun _ φ h => ⟨i, L.isFrame_map_of_pair _ d φ _ h⟩⟩

variable {A B : CommAlgCat.{0} k} {X : Space k} {M : QC X}

abbrev button (y : ProjB M A) : M.obj y.base →ₗ[A] (ProjB.O1 M).sheaf.obj y :=
  (Grass.q _ _).appL y

lemma button_map {y : ProjB M A} {z : ProjB M B} (φ : A ⟶ B)
    (h : (ProjB M).map φ y = z) (m) :
    button z (M.map φ (Grass.base_map_eq h) m) =
      (ProjB.O1 M).sheaf.map φ h (button y m) :=
  (Grass.q M 1).naturality φ h m

lemma local_button {I : Type} (y : ProjB M A) (v : I → M.obj y.base)
    (h : Submodule.span A (Set.range v) = ⊤) :
    ZLocal A fun φ => ∃ i, (ProjB.O1 M).IsFrame
      (button ((ProjB M).map φ y) (M.map φ rfl (v i))) := by
  have e : Submodule.span A (Set.range (button y ∘ v)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, h, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Grass.surjective_q_app y)
  refine (local_line _ y _ e).mono ?_
  rintro _ φ ⟨i,h⟩
  exact ⟨i, button_map φ rfl (v i) ▸ h⟩

namespace Plaid

variable {r : ℕ}

def accent {x : X A} (b : Basis (Fin (r+1)) A (M.obj x)) (v : Fin r → A) :=
  b 0 + ∑ i, v i • b i.succ

lemma span_accent {x : X A} (b : Basis (Fin (r+1)) A (M.obj x)) :
    Submodule.span A (Set.range (accent b)) = ⊤ := by
  refine top_unique ?_
  rw [← b.span_eq, Submodule.span_le]
  let S := Submodule.span A (Set.range (accent b))
  have enter (v) : accent b v ∈ S := Submodule.subset_span ⟨v,rfl⟩
  have head : b 0 ∈ S := by simpa [accent] using enter 0
  rintro _ ⟨i,rfl⟩
  change b i ∈ S
  cases i using Fin.cases with
  | zero => exact head
  | succ i =>
    simpa [accent, ite_smul] using S.sub_mem (enter fun j => if j = i then 1 else 0) head

set_option backward.isDefEq.respectTransparency.types false in
lemma beat_found (y : ProjB M A) (b : Basis (Fin (r+1)) A (M.obj y.base))
    (v) (h : (ProjB.O1 M).IsFrame (button y (accent b v))) : ∃ x, beat b x = y.pt := by
  obtain ⟨e,he⟩ := h
  let f := e.coeffL.toLinearMap.comp (button y)
  have hv : f (accent b v) = 1 := by
    rw [LinearMap.comp_apply, ← he]
    exact e.coeff_vec
  rw [accent, map_add, map_sum] at hv
  simp only [map_smul, smul_eq_mul] at hv
  let x : Slots r → A := Sum.elim (fun i => f (b i.succ)) v

  have ht : tune b x = f := by
    apply b.ext
    intro i
    rw [tune_apply]
    cases i using Fin.cases with
    | zero => rw [score, Fin.cons_zero]; exact sub_eq_iff_eq_add.mpr hv.symm
    | succ => simp [score, x]
  refine ⟨x, QuotientPoint.ext ?_⟩
  change (tune b x).ker = _
  rw [ht]
  simp [f, button]
  exact Grass.ker_q y

lemma beat_cover (y : ProjB M A) (b : Basis (Fin (r+1)) A (M.obj y.base)) :
    ZLocal A fun φ => ∃ x,
      beat ((M.isBC φ (x := y.base) rfl).basis b) x = ((ProjB M).map φ y).pt := by
  refine (local_button y _ (span_accent b)).mono ?_
  rintro B φ ⟨v,h⟩
  apply beat_found ((ProjB M).map φ y) _ (φ ∘ v)
  have e : M.mapL φ (x := y.base) rfl (accent b v) =
      accent ((M.isBC φ (x := y.base) rfl).basis b) (φ ∘ v) := by
    simp only [accent, map_add, map_sum, map_smulₛₗ, IsBC.basis_apply]
    rfl
  erw [← e]
  exact h

end Plaid

abbrev Grid (k : Type) [CommRing k] (I : Type) := CommAlgCat.of k (MvPolynomial I k)

variable {I : Type}

def mark (y : I → A) : Grid k I ⟶ A := CommAlgCat.ofHom (MvPolynomial.aeval y)

lemma mark_X (y : I → A) (i : I) : mark y (MvPolynomial.X i) = y i :=
  MvPolynomial.aeval_X ..

lemma grid_ext (f g : Grid k I ⟶ A) (h : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) :
    f = g := CommAlgCat.hom_ext (MvPolynomial.algHom_ext h)

/-- Single affine parametrization surjective on all local points. -/
def Gridded (X : Space k) : Prop :=
  ∃ (I : Type) (_ : Finite I) (x : X (Grid k I)),
    ∀ (A : CommAlgCat.{0} k) (y : X A),
      ZLocal A fun φ => ∃ t, X.map (mark t) x = X.map φ y

open Profile

variable [IsDomain k] [IsPrincipalIdealRing k] {r : ℕ}

lemma grid_unrestricted (I : Type) [Finite I] : Auditorium.Unrestricted (Grid k I) := by
  apply Auditorium.Unrestricted.of_free
  intro M _ _ r h
  have := h.finite
  have := h.projective
  exact (Quilt.quilt_mv k I).free M

lemma Gridded.proj {M : QC X} (rank : M.HasRank (r+1)) (h : Gridded X) :
    Gridded (ProjB M) := by
  obtain ⟨I, _, x, hx⟩ := h
  obtain ⟨b⟩ : Nonempty (Basis (Fin (r+1)) (Grid k I) (M.obj x)) :=
    grid_unrestricted I (by simpa using rank x)
  let J := I ⊕ Slots r
  let f : Grid k I ⟶ Grid k J := mark fun i => MvPolynomial.X (.inl i)
  let bf := (M.isBC f (x := x) rfl).basis b
  let u : Slots r → Grid k J := fun i => MvPolynomial.X (.inr i)
  refine ⟨J, inferInstance, ⟨X.map f x, beat bf u⟩, ?_⟩
  intro A y
  refine (hx A y.base).bind ?_
  rintro B φ ⟨t,ht⟩
  let z := (ProjB M).map φ y
  change X.map (mark t) x = z.base at ht
  let cb := (M.isBC (mark t) ht).basis b
  refine (beat_cover z cb).mono ?_
  rintro C ψ ⟨v,hv⟩
  let c := (M.isBC ψ (x := z.base) rfl).basis cb
  let g : Grid k J ⟶ C := mark (Sum.elim (ψ ∘ t) v)
  have e : f ≫ g = mark t ≫ ψ := by
    refine grid_ext _ _ fun i => ?_
    change mark _ (mark _ _) = ψ (mark _ _)
    rw [mark_X, mark_X, mark_X]; rfl
  have h : X.map g (X.map f x) = X.map ψ z.base := by
    rw [← X.map_comp, e, X.map_comp, ht]
  have be (i) : M.mapL g h (bf i) = c i := by
    simp only [bf, c, cb, IsBC.basis_apply]
    change M.map g h (M.map f rfl _) = M.map ψ rfl (M.map (mark t) ht _)
    rw [M.map_map, M.map_map]
    congr 1
  refine ⟨Sum.elim (ψ ∘ t) v, ?_⟩
  rw [Space.map_comp]
  refine Grass.map_eq_iff.mpr ⟨h, (beat_map bf c _ be u).trans ?_⟩
  change beat c (g ∘ u) = _
  rw [show g ∘ u = v from funext fun i => mark_X (Sum.elim (ψ ∘ t) v) (.inr i)]
  exact hv

lemma Palace.gridded {S d} (h : Palace X d S) : Gridded X := by
  induction h with
  | start => exact ⟨Empty, inferInstance, (), fun _ _ => .of_forall fun _ => ⟨Empty.elim, rfl⟩⟩
  | step M rank _ _ _ ih => exact ih.proj rank
  | iso e _ ih =>
    obtain ⟨I, _, x, hx⟩ := ih
    refine ⟨I, inferInstance, e.inv.app x, fun A y => ?_⟩
    refine (hx A (e.hom.app y)).mono ?_
    rintro B φ ⟨t, ht⟩
    exact ⟨t, by rw [← e.inv.naturality, ht, ← e.hom.naturality]; simp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto

open Profile AG _root_.CategoryTheory

variable {k : Type} [CommRing k] {n : ℕ} {E : Type} {P : Profile n E}
  {a : Mosaic P.word} {z : P.Marker a k} {s : P.Chart a k}

lemma fits_dense (hs : z.Fits s) {A B : CommAlgCat.{0} k} [IsLocalRing A] [IsLocalRing B]
    (φ : A ⟶ B) (inj : Function.Injective φ) (x : P.Cast a A)
    (hx : Cast.map φ.hom.toRingHom x ∈ s.troupe (algebraMap k B)) :
    x ∈ s.troupe (algebraMap k A) := by
  rw [hs A]
  rw [hs B] at hx
  have h := (z.closed.defines.mem ((P.castSpace a k).map φ x)).mp hx
  erw [QIdeal.naturality, ideal_map_bot_iff,
    (RingHom.injective_iff_ker_eq_bot φ.hom).mp inj, le_bot_iff] at h
  exact (z.closed.defines.mem x).mpr h

lemma fits_proper (hs : z.Fits s) : s.Proper := by
  intro A K _ _ _ _ _ _ f y hy
  obtain ⟨x, rfl⟩ := Cast.map_surjective (A := A) y
  let := f.toAlgebra
  let := ((algebraMap A K).comp f).toAlgebra
  let φ : CommAlgCat.of k A ⟶ CommAlgCat.of k K :=
    CommAlgCat.ofHom { algebraMap A K with commutes' := fun _ => rfl }
  exact ⟨x, fits_dense hs φ (IsFractionRing.injective A K) x hy, rfl⟩


lemma atlasProof : AtlasAPI := by
  constructor
  intro n E P a k _ _ _ z
  obtain ⟨I, _, x, hx⟩ := z.palace.gridded
  let l := a.nonempty_levels.some
  obtain ⟨p, hp⟩ := Auditorium.Unrestricted.cast (P := P) (grid_unrestricted I) l (z.ι.app x)
  let s : P.Chart a k := ⟨l, I, inferInstance, p⟩
  have hs : z.Fits s := by
    intro A _
    have e (t : I → A) :
        Pose.cast l (s.pose (algebraMap k A) t) = z.ι.app (z.C.map (mark t) x) := by
      change Pose.cast l (Pose.map (mark t).hom.toRingHom p) = _
      rw [← Pose.map_cast, hp, z.ι.naturality]; rfl
    apply Set.Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, (e t).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨t, ht⟩ := (hx A y).localRing
      rw [z.C.map_id] at ht
      subst y
      exact ⟨t, e t⟩
  exact ⟨s, hs, fits_proper hs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
