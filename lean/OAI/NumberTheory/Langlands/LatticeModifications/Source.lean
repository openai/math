module

public import OAI.NumberTheory.Langlands.LatticeModifications.GD
public import OAI.NumberTheory.Langlands.AG.CylinderAPI.Cylinder
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints
import OAI.NumberTheory.Langlands.AG.Pullback

/-!
# Acyclicity of the jet source

Ghost gauges interpolate along an affine cylinder: as no regularity is
imposed, one can just switch from one gauge to the other depending on a
vanishing locus. Positive jets lift on affine perfect rings, so this
gives a contraction.
-/



noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space


variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}

open Classical
namespace Gauge

section

variable {R S : Type} [CommRing R] [CommRing S]

open Ghost

def combine (x : R) (g h : MatFamily n E (Ghost p R)) :
    MatFamily n E (Ghost p R) :=
  fun i => Matrix.of fun j k => mk fun q =>
    eval q ((if x ∈ q.asIdeal then g else h) i j k)

lemma eval_combine (x : R) (g h : MatFamily n E (Ghost p R)) (q) :
    MatFamily.map (eval q) (combine x g h) =
      MatFamily.map (eval q) (if x ∈ q.asIdeal then g else h) :=
  funext fun _ => Matrix.ext fun _ _ => eval_mk ..

lemma mat_ext {g h : MatFamily n E (Ghost p R)}
    (e : ∀ q, MatFamily.map (eval q) g = MatFamily.map (eval q) h) : g = h :=
  funext fun i => Matrix.ext fun j k =>
    Ghost.ext fun q => congrArg (fun m => m i j k) (e q)

def switch (x : R) (g h : Gauge n E (Ghost p R)) : Gauge n E (Ghost p R) :=
  ofMatrix (combine x (matrix g) (matrix h)) (combine x (matrix g⁻¹) (matrix h⁻¹))
    (mat_ext fun q => by
      rw [map_mul,eval_combine,eval_combine]
      split <;> rw [← map_mul,matrix_mul_matrix_inv])
    (mat_ext fun q => by
      rw [map_mul,eval_combine,eval_combine]
      split <;> rw [← map_mul,matrix_inv_mul_matrix])

lemma map_cond (x : R) (g h m : Gauge n E (Ghost p R)) (φ : R →+* S)
    (hm : ∀ q : PrimeSpectrum S, (if φ x ∈ q.asIdeal then g else h) = m) :
    Gauge.map (Ghost.map φ) (switch x g h) = Gauge.map (Ghost.map φ) m := by
  apply matrix_injective
  rw [matrix_map,matrix_map]
  refine funext fun i => Matrix.ext fun j k => Ghost.ext fun q => ?_
  change eval q (Ghost.map φ (combine x (matrix g) (matrix h) i j k)) =
    eval q (Ghost.map φ (matrix m i j k))
  rw [eval_map _ _ rfl,eval_map _ _ rfl]
  rw [← hm q]
  simp only [combine,Matrix.of_apply,eval_mk]
  have : x ∈ (PrimeSpectrum.comap φ q).asIdeal ↔ φ x ∈ q.asIdeal := Iff.rfl
  simp only [this]
  split <;> rfl

end
end Gauge

namespace isoJet

variable {l : ℕ∞}

lemma mix [PerfectRing A p] [PerfectRing B p] (hl : 0 < l) (s t : B ⟶ A)
    (x : B) (s0 : s x = 0) (t1 : t x = 1)
    (y z : isoJet p k n E l B) (e : (src ..).app y = (src ..).app z) :
    ∃ w, (src ..).app w = (src ..).app y ∧ (isoJet ..).map s w = (isoJet ..).map s y
      ∧ (isoJet ..).map t w = (isoJet ..).map t z := by
  obtain ⟨L,g,rfl⟩ := exists_pt hl y
  obtain ⟨h,rfl⟩ := exists_pt_of_src hl z (e.symm.trans (src_pt ..))
  refine ⟨pt l L (Gauge.switch x g h),by simp,?_,?_⟩
  · rw [map_pt,map_pt,Gauge.map_cond x g h g]
    intro q
    exact ite_eq_left (by change s x ∈ _; rw [s0]; exact Ideal.zero_mem _)
  · rw [map_pt,map_pt,Gauge.map_cond x g h h]
    intro q
    exact ite_eq_right (by
      change t x ∉ _
      rw [t1]
      exact fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))

variable [BM (Space k)] [Biv (Space k)] [CylinderAPI k p]

public lemma acyclic_src [Finite E] (hl : 0 < l) : BAcyclic (src p k n E l) := by
  apply BAcyclic.of_link
  · intro T _ r
    exact ⟨_, 𝟙 _, r ≫ refl .., .of_iso _, Space.hom_ext fun _ x => src_refl_app _⟩
  intro T _ i j e
  obtain ⟨A,_,a,_,ha⟩ := CylinderAPI.basis (p := p) T
  obtain ⟨B,_,b,s,t,x,hb,es,et,s0,t1⟩ := CylinderAPI.cylinder (p := p) A
  let c := Spec.map b ≫ a
  obtain ⟨w, ew, ws, wt⟩ := mix hl s t x s0 t1 ((c ≫ i).app (𝟙 B)) ((c ≫ j).app (𝟙 B))
    (congrArg (·.app (c.app (𝟙 B))) e)
  refine ⟨_,_,a,_,Spec.map s,Spec.map t,ofPoint w,ha,hb,
    congrArg Spec.map es,congrArg Spec.map et,?_,?_,?_⟩
  · rw [← ofPoint_map,ws,ofPoint_map,ofPoint_app_id]
    change Spec.map s ≫ Spec.map b ≫ a ≫ i = _
    rw [← Category.assoc,← Spec.map_comp,es]; rfl
  · rw [← ofPoint_map,wt,ofPoint_map,ofPoint_app_id]
    change Spec.map t ≫ Spec.map b ≫ a ≫ j = _
    rw [← Category.assoc,← Spec.map_comp,et]; rfl
  · rw [ofPoint_comp,ew,← ofPoint_comp,ofPoint_app_id]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
