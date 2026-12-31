module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Subfield

/-!
# Additive arithmetic for passing to a subfield

* A finite-free splitting up to isogeny on integer rings, using trace coordinates
  and clearing denominators.
* Functorial arithmetic of the induced tiled arrows.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open NumberField
open scoped Ac

namespace Thick

variable {K L : GField}

/-- There are as many coordinates as the relative degree, each coming with an integral
coefficient for the forward inclusion and an additive map back. The sum of composites
is multiplication by a positive integer. -/
structure BasisSplit (h : K ≤ L) where
  r : ℕ
  deg : L.d = r * K.d
  coeff : Fin r → 𝓞 L
  coord : Fin r → (𝓞 L →+ 𝓞 K)
  mult : ℕ
  pos : 0 < mult
  total :
    ∑ i, (inclMul h (coeff i)).comp (coord i) = mult • AddMonoidHom.id (𝓞 L)

section
private def coordOf {L : Type} [Field L] (K : Type) [Field K] [Algebra K L] [FiniteDimensional K L]
    (x : 𝓞 L) : 𝓞 L →+ 𝓞 K :=
  AddMonoidHom.mk'
    (fun y => ⟨Algebra.trace K L ((y : L) * x), Algebra.isIntegral_trace
      (IsIntegral.mul y.prop x.prop)⟩)
    fun y z => RingOfIntegers.ext <| by
      change Algebra.trace K L (((y : L) + z) * x) =
        Algebra.trace K L _ + Algebra.trace K L _
      rw [add_mul, map_add]

end

lemma basisSplit (h : K ≤ L) : Nonempty (BasisSplit h) := by
  classical
  let := (GField.incl h).toAlgebra
  let b := Module.finBasis K L
  let b' := b.traceDual
  obtain ⟨z, hz, hZ⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image b ∪ Finset.univ.image b')
  let α (i) : 𝓞 L := ⟨z • b i, hZ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
    (Finset.mem_univ i)))⟩
  let β (i) : 𝓞 L := ⟨z • b' i, hZ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_univ i)))⟩
  refine ⟨⟨Module.finrank K L,
    (Module.finrank_mul_finrank ℚ K L).symm.trans (mul_comm ..),
    β, (fun i => coordOf K (α i)), (z ^ 2).toNat, Int.pos_iff_toNat_pos.mp (sq_pos_of_ne_zero hz),
    ?_⟩⟩
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
  apply IsFractionRing.injective (𝓞 L) L
  rw [map_sum, map_nsmul, ← natCast_zsmul, Int.toNat_of_nonneg (sq_nonneg z)]
  change ∑ i, (z • b' i) *
    algebraMap K L (Algebra.trace K L ((x : L) * (z • b i))) = z ^ 2 • (x : L)
  refine Eq.trans ?_ (congrArg (fun y : L => z ^ 2 • y) (b'.sum_repr x))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [b']
  rw [mul_smul_comm, map_zsmul, map_zsmul, b.traceDual_repr_apply,
    Algebra.traceForm_apply, Algebra.smul_def (_ : K), sq, mul_smul, smul_mul_assoc,
    mul_smul_comm, mul_comm]

namespace Port

/-- The map onto a thick port directly from sequences of algebraic integers. -/
def printInt (b : Port K) (x : ℕ → 𝓞 K) : b.label :=
  b.rep.cls fun j => b.red j (x j)

lemma printInt_add (b : Port K) (x y : ℕ → 𝓞 K) :
    b.printInt (x + y) = b.printInt x + b.printInt y := by
  change b.rep.cls _ = b.rep.cls _ + b.rep.cls _
  rw [← b.rep.cls_add]
  refine congrArg b.rep.cls (funext fun j => ?_)
  exact map_add (b.red j) _ _

lemma surjective_printInt (b : Port K) : Function.Surjective b.printInt := by
  intro y
  obtain ⟨z, rfl⟩ := b.rep.surjective_cls y
  choose x hx using fun j => b.surjective_red j (z j)
  exact ⟨x, congrArg b.rep.cls (funext hx)⟩

end Port

variable (p : Nat.Primes) (D : ℝ)

lemma tileRead_printInt (f : 𝓞 K →+ 𝓞 L) (x) :
    tileRead p D f ((tile K p D).printInt x) =
      (tile L p D).printInt (fun j => f (x j)) :=
  ((tileRead_reps p D f).apply_cls (fun j => (tile K p D).red j (x j))).trans
    (congrArg (tile L p D).rep.cls (funext fun j => tileAdd_red p D f j (x j)))

lemma tileRead_id :
    tileRead p D (.id (𝓞 K)) = .id _ _ := by
  ext x
  obtain ⟨y, rfl⟩ := (tile K p D).surjective_printInt x
  exact tileRead_printInt ..

lemma tileRead_comp {M : GField} (g : 𝓞 L →+ 𝓞 M) (f : 𝓞 K →+ 𝓞 L) :
    tileRead p D (g.comp f) = (tileRead p D g).comp (tileRead p D f) := by
  ext x
  obtain ⟨y, rfl⟩ := (tile K p D).surjective_printInt x
  rw [ALab.Approx.comp_apply, tileRead_printInt, tileRead_printInt, tileRead_printInt]
  rfl

lemma tileRead_add (f g : 𝓞 K →+ 𝓞 L) :
    tileRead p D (f + g) = tileRead p D f + tileRead p D g := by
  ext x
  obtain ⟨y, rfl⟩ := (tile K p D).surjective_printInt x
  rw [ALab.Approx.add_apply, tileRead_printInt, tileRead_printInt, tileRead_printInt,
    ← Port.printInt_add]
  rfl

lemma onTile_id : onTile p D (.id (𝓞 K)) = aid (tile K p D).row := by
  rw [onTile, tileRead_id]
  exact plan.dual_id _

lemma onTile_comp {M : GField} (g : 𝓞 L →+ 𝓞 M) (f : 𝓞 K →+ 𝓞 L) :
    onTile p D (g.comp f) = onTile p D g ≫ₐ onTile p D f := by
  unfold onTile
  erw [tileRead_comp, ← plan.dual_comp]
  rfl

lemma onTile_add (f g : 𝓞 K →+ 𝓞 L) :
    onTile p D (f + g) = onTile p D f + onTile p D g := by
  unfold onTile
  erw [tileRead_add, ← map_add]
  rfl

end Thick

end OAI.NumberTheory.Langlands.WeightMonodromy
