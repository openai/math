module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.AG.PerfectionLocalization
import OAI.NumberTheory.Langlands.HasRank.BasisOpen

/-! # Local frames and patching lattices -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
open AG _root_.WittVector WittVector Matrix

variable {k : Type} [CommRing k] {p n : ℕ} [Fact p.Prime] {A B C : CommAlgCat.{0} k}

open Module

def generated (a : G p n A) : Lat.Sub p n A :=
  Submodule.span _ (Set.range a.col)

lemma mul_vec_imb (g : G p n A) (v : Fin n → WittVector p A) :
    g *ᵥ (algebraMap _ _ ∘ v) = ∑ i, v i • g.col i := by
  simp only [← mulVec_cols, Function.comp_apply, algebraMap_smul]

lemma mem_generated (a : G p n A) (x : Lat.Vec p n A) :
    x ∈ generated a ↔ ∃ v : Fin n → WittVector p A,
      a *ᵥ (algebraMap _ _ ∘ v) = x := by
  simp only [generated, Submodule.mem_span_range_iff_exists_fun, mul_vec_imb]

lemma generated_le (a b : G p n A) :
    generated b ≤ generated a ↔ ∃ d, a * imb d = b := by
  rw [generated, Submodule.span_le]
  constructor
  · intro h
    choose v hv using fun i ↦ (mem_generated a _).mp (h ⟨i,rfl⟩)
    exact ⟨of fun i j ↦ v j i, Matrix.ext fun i j ↦ congrFun (hv j) i⟩
  · rintro ⟨d,rfl⟩ _ ⟨j,rfl⟩
    exact (mem_generated ..).mpr ⟨d.col j,rfl⟩

variable [ZeroCast k p]

def lattice [PerfectRing A p] (g : (G p n A)ˣ) : Lat p n A :=
  Lat.gauge g (Lat.std ..)

lemma lattice_sub [PerfectRing A p] (g : (G p n A)ˣ) :
    (lattice g).sub = generated g.val := by
  refine Submodule.ext fun x ↦ ?_
  rw [lattice, Lat.gauge, Lat.mem_transport, mem_generated]
  constructor
  · rintro ⟨y,h,rfl⟩
    choose v hv using Lat.mem_std.mp h
    exact ⟨v, by rw [show algebraMap _ _ ∘ v = y from funext hv]; rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_, Lat.mem_std.mpr (fun i ↦ ⟨v i,rfl⟩), rfl⟩

lemma exists_lattice [PerfectRing A p] (L : Lat p n A)
    (b : Basis (Fin n) (WittVector p A) L.sub) :
    ∃ g, L = lattice g := by
  obtain ⟨g,hg⟩ := MatUnit.aut.surjective (L.isBC.basis b).equivFun.symm
  have eq : g.val.col = L.sub.subtype ∘ b := by
    funext i
    rw [← mulVec_single_one, ← MatUnit.aut_apply, hg]
    apply (L.isBC.basis b).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = (L.isBC.basis b).equivFun (Lat.inc _ (b i))
    rw [← L.isBC.basis_apply b i]
    funext j
    simp only [Basis.equivFun_self, Pi.single_apply, eq_comm]
  refine ⟨g, Lat.ext ?_⟩
  rw [lattice_sub, generated, eq, Set.range_comp, ← Submodule.map_span,
    b.span_eq, Submodule.map_top, Submodule.range_subtype]

lemma locally_lattice (L : Lat p n A) (q : PrimeSpectrum A) :
    ∃ s ∉ q.asIdeal, ∀ {B : CommAlgCat.{0} k} [PerfectRing B p]
      (f : A ⟶ B), IsUnit (f s) → ∃ g, L.map f.hom.toRingHom = lattice g := by
  obtain ⟨s,hs,h⟩ := HasRank.basis_open (ι := Fin n) (by simpa using L.rank)
    (PrimeSpectrum.comap (constantCoeff (p := p)) q)
  refine ⟨constantCoeff s,hs, ?_⟩
  intro B _ f hf
  obtain ⟨b⟩ := h (L.baseMap f.hom.toRingHom) (L.isBC_baseMap _)
    ((isUnit_iff_coeff_zero _).mpr hf)
  exact exists_lattice _ b

lemma map_lattice [PerfectRing A p] [PerfectRing B p] (f : A ⟶ B) (g : (G p n A)ˣ) :
    (lattice g).map f.hom.toRingHom = lattice (MatUnit.map (Ghost.res f) g) := by
  rw [lattice, Lat.map_gauge, Lat.map_std]; rfl

variable [PerfectRing k p] [PerfectRing A p] {ι : Type} [Finite ι] {s : ι → A}

lemma glue (g : Frames p n s) (hs : Cover s) (hg : Compatible g) :
    ∃ L : Lat p n A, ∀ i,
      L.map (toAway (s i)).hom.toRingHom = lattice (g i) := by
  let := Fintype.ofFinite ι
  obtain ⟨L,x,u,hL,hu,hx⟩ := patch g hs hg
  refine ⟨L, ?_⟩
  intro i
  apply Lat.ext
  rw [Lat.map_sub, hL, lattice_sub]
  apply le_antisymm
  · rw [spanMap_le, Submodule.span_le]
    rintro _ ⟨⟨j,a⟩,rfl⟩
    exact (generated_le _ _).mpr ⟨_,(hx j i).symm⟩
      (Submodule.subset_span ⟨a,rfl⟩)
  · obtain ⟨v,hv⟩ := (hu i).exists_right_inv
    apply le_trans (b := generated (restrict (toAway (s i)) (x i)))
    · exact (generated_le _ _).mpr
        ⟨v, by rw [hx, mul_assoc, ← map_mul, hv, map_one, mul_one]⟩
    · rw [generated, Submodule.span_le]
      rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span ⟨(x i).col a,Submodule.subset_span ⟨(i,a),rfl⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
