module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna
public import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
public import OAI.NumberTheory.Langlands.AG.SpacePatch
public import OAI.NumberTheory.Langlands.VClosed.VClosed
public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! Vanishing on a neighborhood via valuation probes. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna

open AG Space

variable {G : Savanna} {ι : Type} {X : Space G.k}

def meadowOrigin (G : Savanna) (ι : Type) : pt G.k ⟶ G.meadow ι where
  app := fun _ _ => 0
  naturality _ _ := funext fun _ => (map_zero _).symm

def vanishes (i : ι) : (G.meadow ι).Pt → Prop :=
  Pt.lift (fun v q => core.proj G.p _ (v i) ∈ q.asIdeal) (by
    intro A B f v q
    change (_ ∈ q.asIdeal) = (f _ ∈ q.asIdeal)
    rw [show core.proj _ _ (((G.meadow ι).map f v) i) = f (core.proj _ _ (v i)) from
      congrArg (fun a => a (v i)) (core.map_proj _ f)])

def vanishesAt (f : X ⟶ G.meadow ι) (i : ι) (x : X.Pt) : Prop :=
  vanishes i (ptMap f x)

lemma vanishes_point (f : X ⟶ G.meadow ι) (i : ι)
    {A : G.Alg} (x : X A) (q : PrimeSpectrum A) :
    vanishesAt f i (point x q) ↔ core.proj G.p _ (f.app x i) ∈ q.asIdeal := by
  simp only [vanishesAt,ptMap_point,vanishes,Pt.lift_point]

variable [IsScheme X]

lemma eq_origin [IsPerfect G.p X] (f : X ⟶ G.meadow ι)
    (hf : ∀ i x, vanishesAt f i x) :
    f = toPt _ ≫ G.meadowOrigin _ := by
  have := (G.meadow_affine ι).scheme
  apply PerfectLocal.hom_ext G.p
  intro A _ x
  have : IsReduced A := (isReduced_iff_pow_one_lt G.p G.prime.out.one_lt).mpr fun _ hx =>
    (PerfectRing.bijective_frobenius (R := A) («p» := G.p)).injective
      (hx.trans (zero_pow G.prime.out.ne_zero).symm)
  funext i
  change f.app x i = 0
  have hz : Function.Bijective (core.proj G.p A) :=
    (CategoryTheory.isIso_iff_bijective ((forget _).map (core.proj G.p A))).mp inferInstance
  apply hz.1
  rw [map_zero]
  apply IsReduced.eq_zero
  exact nilpotent_iff_mem_prime.mpr fun J h => (vanishes_point f i x ⟨J,h⟩).mp (hf ..)

open IsLocalRing

lemma germ_origin (f : X ⟶ G.meadow ι) (x : X.Pt)
    (hf : ∀ (A : G.Alg) [IsDomain A] [ValuationRing A] [PerfectRing A G.p] (y : X A),
      point y (closedPoint _) = x → ∀ i, core.proj G.p _ (f.app y i) = 0)
    (i : ι) :
    x ∈ interior {x | vanishesAt f i x} := by
  obtain ⟨A,t,h, q,rfl⟩ := IsScheme.exists_chart x
  rw [← compl_compl (interior _), ← closure_compl]
  intro e
  have l := h.point_isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage
    (show q ∈ point t ⁻¹' closure _ from e)
  let v := core.proj G.p _ (f.app t i)
  let S := PrimeSpectrum.basicOpen v
  have eS : point t ⁻¹' {x | vanishesAt f i x}ᶜ = S :=
    Set.ext fun q => not_congr (vanishes_point f i t q)
  rw [eS] at l
  obtain ⟨p,hp,lt⟩ := (PatchClosed.of_basic S.isOpen
    (PrimeSpectrum.isCompact_basicOpen v)).exists_specializes l
  obtain ⟨V,_,_,_,y,e₁,e₂⟩ := exists_valuation (lt.map h.point_isOpenEmbedding.continuous)
  have : CharP V G.p := charP_of_injective_algebraMap (algebraMap G.k V).injective G.p
  have : PerfectRing V G.p := (VClosed.mk (R := V)).perfect G.p
  have hz : vanishesAt f i (point t p) := by
    rw [← e₁, vanishes_point,hf V y e₂]
    exact Ideal.zero_mem _
  exact (show p ∈ point t ⁻¹' {x | vanishesAt f i x}ᶜ from eS.symm ▸ hp) hz

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna
