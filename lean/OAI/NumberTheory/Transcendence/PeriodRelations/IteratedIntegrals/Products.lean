module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lattice

/-!
# Finite products of commutative algebraic groups

Unbundled index family. Product characterized on functor of points.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

open AGp

variable {ι : Type*} {S : Scheme.{0}}

/-- Product of AGps, exhibited by projections. -/
structure ProductAV (As : ι → AGp S) where
  A : AGp S
  π : ∀ i, A ⟶ As i
  isProduct {R : Type} [CommRing R] (s : S.pt R) :
    Function.Bijective (fun x i => (π i).pt s x)

namespace ProductAV
variable {As : ι → AGp S} (p : ProductAV As)
variable {R : Type} [CommRing R] (s : S.pt R)

/-- Product on points. -/
def ptEquiv : p.A.pt s ≃+ (∀ i, (As i).pt s) :=
  AddEquiv.ofBijective (AddMonoidHom.pi (fun i => (p.π i).pt s)) (p.isProduct s)

@[simp] lemma ptEquiv_apply (x) (i : ι) :
    p.ptEquiv s x i = (p.π i).pt s x := rfl

@[simp] lemma pt_ptEquiv_symm (f) (i : ι) :
    (p.π i).pt s ((p.ptEquiv s).symm f) = f i :=
  congrFun ((p.ptEquiv s).apply_symm_apply f) i

lemma pt_ext {s : S.pt R} {x y : p.A.pt s} (h : ∀ i, (p.π i).pt s x = (p.π i).pt s y) :
    x = y := (p.ptEquiv s).injective (funext h)

lemma alg_ext {X : SFT S} {f g : X ⟶ p.A.alg}
    (h : ∀ i, f ≫ (p.π i).alg = g ≫ (p.π i).alg) :
    f = g := p.A.run_ext fun x => p.pt_ext fun i => by rw [← run_comp_alg, h, run_comp_alg]

variable {X : SFT S} {G : AGp S}

def liftAlg (f : ∀ i, X ⟶ (As i).alg) : X ⟶ p.A.alg :=
  p.A.ofPt (fun x => (p.ptEquiv _).symm fun i => (As i).run (f i) x) (by
    intro R R' _ _ s x φ
    apply p.pt_ext; intro i
    rw [Hom.naturality, pt_ptEquiv_symm, pt_ptEquiv_symm, run_map])

@[simp] lemma run_liftAlg (f : ∀ i, X ⟶ (As i).alg) (x : X.pt s) :
    p.A.run (p.liftAlg f) x = (p.ptEquiv _).symm fun i => (As i).run (f i) x := by
  rw [liftAlg, run_ofPt]

@[reassoc (attr := simp)]
lemma liftAlg_π (f : ∀ i, X ⟶ (As i).alg) (i) :
    p.liftAlg f ≫ (p.π i).alg = f i :=
  (As i).run_ext fun _ => by rw [run_comp_alg, run_liftAlg, pt_ptEquiv_symm]

lemma ext {f g : G ⟶ p.A} (h : ∀ i, f ≫ p.π i = g ≫ p.π i) :
    f = g :=
  alg_injective (p.alg_ext fun i => by rw [← comp_alg, h, comp_alg])

def lift (f : ∀ i, G ⟶ As i) : G ⟶ p.A where
  pt s := (p.ptEquiv s).symm.toAddMonoidHom.comp (AddMonoidHom.pi fun i => (f i).pt s)
  naturality := by
    intro R R' _ _ s s' φ h x
    apply p.pt_ext; intro i
    rw [Hom.naturality]
    change (p.π i).pt s' ((p.ptEquiv s').symm _) = (As i).map _ _ ((p.π i).pt s ((p.ptEquiv s).symm _))
    rw [pt_ptEquiv_symm, pt_ptEquiv_symm]
    exact (f i).naturality φ h x

lemma lift_pt (f : ∀ i, G ⟶ As i) (x : G.pt s) :
    (p.lift f).pt s x = (p.ptEquiv s).symm (fun i => (f i).pt s x) := rfl

@[simp] lemma pt_lift_pt (f : ∀ i, G ⟶ As i) (x : G.pt s) (i) :
    (p.π i).pt s ((p.lift f).pt s x) = (f i).pt s x := by rw [lift_pt, pt_ptEquiv_symm]

@[reassoc (attr := simp)] lemma lift_π (f : ∀ i, G ⟶ As i) (i) :
    p.lift f ≫ p.π i = f i := Hom.ext fun _ x => pt_lift_pt p _ f x i

@[simp] lemma lift_alg (f : ∀ i, G ⟶ As i) :
    (p.lift f).alg = p.liftAlg (fun i => (f i).alg) :=
  p.alg_ext fun i => by rw [← comp_alg, lift_π, liftAlg_π]

/-- Product uniqueness. -/
def iso (q : ProductAV As) : p.A ≅ q.A where
  hom := q.lift p.π
  inv := p.lift q.π
  hom_inv_id := p.ext fun i => by simp
  inv_hom_id := q.ext fun i => by simp

open Classical in
/-- Inclusions. -/
def ιHom (i) : As i ⟶ p.A := p.lift (Pi.single i (𝟙 _))

@[reassoc (attr := simp)] lemma ιHom_π (i) :
    p.ιHom i ≫ p.π i = 𝟙 _ := by classical simp [ιHom]

@[reassoc (attr := simp)] lemma ιHom_π_of_ne {i j} (h : i ≠ j) :
    p.ιHom i ≫ p.π j = 0 := by classical simp [ιHom, Pi.single_eq_of_ne h.symm]

lemma total [Fintype ι] : ∑ i, p.π i ≫ p.ιHom i = 𝟙 _ := by
  classical
  apply p.ext; intro i
  rw [Preadditive.sum_comp, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [ιHom_π_of_ne p h]
  · simp

/-- Reindex a product. -/
def reindex {κ : Type*} (e : κ ≃ ι) : ProductAV (fun i => As (e i)) where
  A := p.A
  π i := p.π (e i)
  isProduct s := (Equiv.piCongrLeft' _ e.symm).bijective.comp (p.isProduct s)

private lemma exists_av [Finite ι] (As : ι → AGp S) :
    ∃ p : ProductAV As, (∀ i, (As i).AbVar) → p.A.AbVar := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨p,hp⟩ := ih (fun i => As (e i))
    have eq : (fun i => As (e (e.symm i))) = As := by ext i; simp
    rw [← eq]
    refine ⟨p.reindex e.symm, fun h => hp fun i => ?_⟩
    simpa using h (e i)
  | h_empty =>
    refine ⟨⟨trivialGp S, fun i => i.elim, fun s => ?_⟩, fun _ => abVar_trivial _⟩
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  | h_option ih =>
    obtain ⟨p,hp⟩ := ih (fun i => As (some i))
    let P := (As none).prod p.A
    let π : ∀ i, P ⟶ As i
      | none => fst _ _
      | some i => snd _ _ ≫ p.π i
    refine ⟨⟨P,π,fun s => ?_⟩, fun h => (h none).prod (hp (fun i => h (some i)))⟩
    constructor
    · intro x y eq
      exact prod_pt_ext (congrFun eq none) (p.pt_ext fun i => congrFun eq (some i))
    · intro f
      refine ⟨pairPt (f none) ((p.ptEquiv s).symm fun i => f (some i)), funext ?_⟩
      rintro (_|i) <;> simp [π, P]

instance [Finite ι] : Nonempty (ProductAV As) :=
  (exists_av As).elim fun p _ => ⟨p⟩

lemma av [Finite ι] (h : ∀ i, (As i).AbVar) : p.A.AbVar :=
  (exists_av As).elim fun q hq => (hq h).iso (q.iso p)

section Lie

variable [IsLocalRing R]

lemma lie_ext [Finite ι] {s : S.pt R} {x y : p.A.Lie s}
    (h : ∀ i, (p.π i).d s x = (p.π i).d s y) : x = y := by
  cases nonempty_fintype ι
  have : (∑ i, p.π i ≫ p.ιHom i).d s x = (∑ i, p.π i ≫ p.ιHom i).d s y := by
    simp [d_sum, LinearMap.sum_apply, h]
  simpa [p.total] using this

lemma d_π_sum [Fintype ι] (x : ∀ i, (As i).Lie s) (i) :
    (p.π i).d s (∑ j, (p.ιHom j).d s (x j)) = x i := by
  classical
  rw [map_sum]
  simp_rw [← LinearMap.comp_apply, ← d_comp]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [p.ιHom_π_of_ne h]
  · simp

section
variable [Finite ι]

def lieEquiv : p.A.Lie s ≃ₗ[R] (∀ i, (As i).Lie s) :=
  LinearEquiv.ofBijective (LinearMap.pi (fun i => (p.π i).d s))
    ⟨fun _ _ h => p.lie_ext fun i => congrFun h i, by
      cases nonempty_fintype ι
      exact fun x => ⟨_, funext fun i => p.d_π_sum s x i⟩⟩

@[simp] lemma lieEquiv_apply (x) (i) : p.lieEquiv s x i = (p.π i).d s x := rfl

@[simp] lemma d_lieEquiv_symm (y) (i) :
    (p.π i).d s ((p.lieEquiv s).symm y) = y i :=
  congrFun ((p.lieEquiv s).apply_symm_apply y) i

end
lemma lieEquiv_symm_sum [Fintype ι] (y) :
    (p.lieEquiv s).symm y = ∑ i, (p.ιHom i).d s (y i) :=
  p.lie_ext fun i => by rw [d_lieEquiv_symm, d_π_sum]

lemma dim {k : Type} [Field k] [Fintype ι] {As : ι → AGp (Sp k)} (p : ProductAV As) :
    p.A.dim = ∑ i, (As i).dim := by
  rw [AGp.dim, (p.lieEquiv _).finrank_eq, Module.finrank_pi_fintype]
  rfl

end Lie

section

variable [Finite ι] [ExpTheory] (s : S.pt ℂ)

lemma mem_latticeQ (v : p.A.Lie s) :
    v ∈ p.A.latticeQ s ↔ ∀ i, (p.π i).d s v ∈ (As i).latticeQ s := by
  refine ⟨fun h i => d_latticeQ _ _ h, fun h => ?_⟩
  cases nonempty_fintype ι
  rw [← (p.lieEquiv s).symm_apply_apply v, lieEquiv_symm_sum]
  exact Submodule.sum_mem _ fun i _ => d_latticeQ _ _ (h i)

@[simp] lemma lieEquiv_symm_mem_latticeQ (y) :
    (p.lieEquiv s).symm y ∈ p.A.latticeQ s ↔ ∀ i, y i ∈ (As i).latticeQ s := by
  simp [p.mem_latticeQ]

end

lemma lieEquiv_symm_single [Finite ι] [DecidableEq ι] [IsLocalRing R] (i : ι)
    (x : (As i).Lie s) :
    (p.lieEquiv s).symm (Pi.single i x) = (p.ιHom i).d s x := by
  cases nonempty_fintype ι
  rw [lieEquiv_symm_sum, Finset.sum_eq_single i] <;> simp +contextual [Pi.single_eq_of_ne]

end ProductAV

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
