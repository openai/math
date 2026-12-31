module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Strap
import OAI.NumberTheory.Langlands.AG.Specializes
import OAI.NumberTheory.Langlands.AG.Space.Lift

/-!
# Sail harnesses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open _root_.CategoryTheory AG Space Wall QC
open Link
variable {R : Roster} {S : Shape R} {A : R.Alg}

section
variable {B : Type} [CommRing B] [IsDomain B] [ValuationRing B]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

private lemma trim (v : J → B) :
    ∃ g : (J → B) →ₗ[B] B, Function.Surjective g ∧
      ∃ a, ∀ i, v i = a * g (Pi.single i 1) := by
  obtain ⟨k, hk⟩ : ∃ k, ∀ i, v k ∣ v i := by
    obtain ⟨k, _, hk⟩ := Finset.exists_maximalFor
      (fun i => Ideal.span {v i}) _ Finset.univ_nonempty
    exact ⟨k, fun i => Ideal.span_singleton_le_span_singleton.mp
      ((total_of (· ≤ ·) _ _).elim id (hk (Finset.mem_univ i)))⟩
  choose w hw using hk
  let b := Pi.basisFun B J
  let g := b.constr B (Function.update w k 1)
  have val (i) : g (Pi.single i 1) = Function.update w k 1 i := by
    simpa [g,b] using b.constr_basis B (Function.update w k 1) i
  refine ⟨g, fun x => ⟨x • Pi.single k 1, ?_⟩, v k, fun i => ?_⟩
  · rw [map_smul, val, Function.update_self, smul_eq_mul, mul_one]
  · rw [val, Function.update_apply]
    split
    · subst i; rw [mul_one]
    · exact hw i

end

private lemma filled [PerfectRing A R.p]
    (g : ∀ j : S.Panel, (S.Seat j → A) →ₗ[A] A) (hg : ∀ j, Function.Surjective (g j)) :
    ∃ y : S.sailSpace A, ∀ j, (panel j y).pt.kernel = LinearMap.ker (g j) := by
  let v (j) : Grass (S.sailForms j) 1 A :=
    ⟨default, LinearMap.ker (g j),
      (HasRank.self A).equiv ((g j).quotKerEquivOfSurjective (hg j)).symm⟩
  let d : DirSpace S.sailForms A := ⟨default, v, fun _ => rfl⟩
  obtain ⟨y,ey⟩ := (perfection.proj_bijective R.p).surjective d
  change S.sailProj.app y = d at ey
  exact ⟨y, fun j => by erw [panel, ey]; rfl⟩

private lemma grip_rel (j : S.Panel) (y : S.sailSpace A) (e : (S.sailLine j).Frame y)
    (g : (S.Seat j → A) →ₗ[A] A)
    (h : (panel j y).pt.kernel = LinearMap.ker g) :
    ∃ a : A, ∀ v, g v = a * grip j y e v := by
  obtain ⟨w,hw⟩ := grip_surj j y e 1
  refine ⟨g w, fun v => ?_⟩
  have mem : v - (grip j y e v) • w ∈ LinearMap.ker (grip j y e) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
  rw [grip_ker, h, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at mem
  exact mem.trans (mul_comm _ _)

private lemma buckle {k : Type} [CommRing k] {X : Space k}
    {L : Line X} {B : CommAlgCat.{0} k} [IsLocalRing B] {x : X B}
    (e : L.dual.Frame x) :
    ∃ d : L.Frame x, ∀ (v : L.dual.sheaf.obj x) (w),
      happ (E := L.bund) v w = e.coeff v * d.coeff w := by
  obtain ⟨a⟩ := Line.Frame.nonempty L x
  let d := a.scale (a.dual.ratio e)⁻¹
  have hd : d.dual = e := by
    rw [show d = a.scale _ from rfl, Line.Frame.dual_scale, inv_inv, Line.Frame.scale_ratio]
  refine ⟨d, fun v w => ?_⟩
  calc
    _ = happ (E := L.bund) (e.coeff v • d.dual.vec) w := by rw [hd, e.coeff_smul_vec]
    _ = e.coeff v * d.coeff w := by rw [d.vec_dual]; rfl

theorem harnessLaw (seat : ∀ j, Nonempty (S.Seat j)) : HarnessLaw S where
  unit _ y e j := harness_unit j y e
  lift V alg δ := by
    have := V.closed_perfect R.p
    choose g hg a ha using fun j => trim (cell δ j)
    obtain ⟨y,hy⟩ := filled g hg
    let e (j) := (Line.Frame.nonempty (S.sailLine j) y).some
    choose b hb using fun j => grip_rel j y (e j) (g j) (hy j)
    refine ⟨y, ⟨⟨⟨e⟩, fun j => a j * b j, fun j i => ?_⟩⟩⟩
    rw [ha, hb, mul_assoc]
    rfl
  jib {f} v V x e := by
    let y := f.toSail.app (f.yachtOpen.ι.app x)
    let e' (j) : (S.sailLine j).dual.Frame y := ⟨(e j).coeffL⟩
    choose d hd using fun j => buckle (e' j)
    refine ⟨⟨⟨d⟩, fun j => (e j).coeff ((v.v j).eval x), ?_⟩, fun _ => rfl⟩
    exact fun j i => (v.coord x j i).trans (hd j ((v.v j).eval x) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
