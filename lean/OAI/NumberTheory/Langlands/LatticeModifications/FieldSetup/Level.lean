module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Formula
import OAI.NumberTheory.Langlands.LatticeModifications.Shear
import OAI.NumberTheory.Langlands.MGL.Level

/-! The default level shear tests all finite places, without a good-prime assumption. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix Rep MGL

section

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

private lemma entry (x : R) (i j) :
    (shearBy ι x).val i j =
      (if i = j then 1 else 0) +
      if i.1 = .std ∧ j.1 = .triv ∧ i.2 = j.2 then x else 0 := by
  rw [shearBy_apply]
  by_cases h : i = j
  · subst j
    rcases i with ⟨a,i⟩
    cases a <;> simp
  · simp [h]

private lemma left (x : R) (g : GL (Part × ι) R) (a i j) :
    (shearBy ι x * g).val (a,i) j =
      g.val (a,i) j + if a = .std then x * g.val (.triv,i) j else 0 := by
  by_cases h : a = .std <;>
    simp [Units.val_mul, Matrix.mul_apply, entry, add_mul, Finset.sum_add_distrib,
      Fintype.sum_prod_type, ite_and, h]

private lemma right (x : R) (g : GL (Part × ι) R) (b i j) :
    (g * shearBy ι x).val i (b,j) =
      g.val i (b,j) + if b = .triv then g.val i (.std,j) * x else 0 := by
  by_cases h : b = .triv <;>
    simp [Units.val_mul, Matrix.mul_apply, entry, mul_add, Finset.sum_add_distrib,
      Fintype.sum_prod_type, ite_and, h]

end

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (p : Nat.Primes)

private noncomputable abbrev plane := S.regLin (coeffP F p)

private noncomputable def cell (g : MGL S.n (Axis F p)) (a b : Part) :
    S.BoxMat (Axis F p) :=
  if a = b then (S.dispatch a g).val
  else if a = .std ∧ b = .triv then (S.conductor : ℚ_[p.val])⁻¹ • (g.val - 1)
  else 0

private lemma block (g) (a b i j) :
    ((S.staticShear p)⁻¹ * S.triple (coeffP F p).toRingHom g * S.staticShear p).val (a,i) (b,j) =
      S.plane p (S.cell p g a b) i j := by
  have h : S.plane p 1 = 1 := map_one (S.reg (coeffP F p).toRingHom)
  rw [staticShear, inv_shearBy, right, left, left]
  simp only [triple_apply, show ⇑(S.reg (coeffP F p).toRingHom) = S.plane p from rfl]
  cases a <;> cases b <;> simp [cell, dispatch, h]
  ring

private lemma whole_iff (g) :
    Whole ((S.staticShear p)⁻¹ * S.triple (coeffP F p).toRingHom g * S.staticShear p) ↔
      ∀ v a b i j, ‖S.cell p g a b i j v‖ ≤ 1 := by
  constructor
  · intro h v a b i j
    refine (coeffP_norm_le F p _).mp (fun u w => ?_) v
    have e := h (a,i,u) (b,j,w)
    rwa [block] at e
  · rintro h ⟨a,i,u⟩ ⟨b,j,w⟩
    rw [block]
    exact (coeffP_norm_le F p _).mpr (fun v => h v a b i j) u w

private lemma cell_iff (t : AtPrime S.n F p) (v : AbovePrime F p) :
    (∀ a b i j, ‖S.cell p (weave _ t) a b i j v‖ ≤ 1) ↔
      t v ∈ levelAt S.n S.conductor v.1.toPlace := by
  let g := weave _ t
  have e (i j) : ‖S.cell p g .std .triv i j v‖ ≤ 1 ↔
      ‖((t v).val - 1) i j‖ ≤ ‖(S.conductor : v.1.Comp)‖ := by
    have he : (g.val - 1) i j v = ((t v).val - 1) i j := by
      simp only [Matrix.sub_apply, Pi.sub_apply, Matrix.one_apply, ite_apply]
      rfl
    rw [cell, ite_eq_right (by decide), ite_eq_left (by decide), Matrix.smul_apply,
      Pi.smul_apply, norm_smul, he, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (NeZero.ne _)),
      mul_one, ← map_natCast (algebraMap ℚ_[p.val] v.1.Comp), norm_algebraMap']
  rw [mem_levelAt, mem_maxK_iff]
  constructor
  · exact fun h => ⟨⟨fun i j => h .std .std i j, fun i j => h .dual .dual j i⟩,
      fun i j => (e i j).mp (h ..)⟩
  · rintro ⟨⟨ha,hb⟩,hc⟩ a b i j
    by_cases h : a = b
    · subst b
      cases a
      · exact ha i j
      · exact hb j i
      · simp [cell, dispatch, one_apply, ite_apply]; split <;> simp
      · simp [cell, dispatch, one_apply, ite_apply]; split <;> simp
    · by_cases h' : a = .std ∧ b = .triv
      · obtain ⟨rfl,rfl⟩ := h'
        exact (e i j).mpr (hc i j)
      · simp [cell, h, h']

private lemma static_level (g) :
    Whole ((S.staticShear p)⁻¹ * S.Wp p g * S.staticShear p) ↔
      ∀ v : AbovePrime F p, eval v.1.toPlace g ∈ levelAt S.n S.conductor v.1.toPlace := by
  rw [recipe_p, whole_iff]
  exact forall_congr' (S.cell_iff p _)

public lemma principal_level (h : S.tilt = none ∨ ¬ p.val ∣ S.conductor) (g) :
    Whole ((S.shearP p)⁻¹ * S.Wp p g * S.shearP p) ↔
      ∀ v : AbovePrime F p, eval v.1.toPlace g ∈ levelAt S.n S.conductor v.1.toPlace := by
  rw [← static_level]
  rcases h with h|h
  · rw [S.shearP_eq p h, staticShear]
  · have e {u} (hu : Whole u ∧ Whole u⁻¹) :
        Whole (u⁻¹ * S.Wp p g * u) ↔ Whole (S.Wp p g) := by
      refine ⟨fun hw => ?_, fun hw => (hu.2.mul hw).mul hu.1⟩
      simpa [mul_assoc] using (hu.1.mul hw).mul hu.2
    rw [e (S.whole_shearP p h), e (S.whole_staticShear p h)]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
