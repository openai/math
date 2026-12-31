module

public import OAI.NumberTheory.Langlands.LocalFieldMonogenicity
public import OAI.NumberTheory.Langlands.Ram.Lower
import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

/-!
# Contact via integral generator

The contact is attained at any single generator of the integers.
When positive it is also attained at every uniformizer, because
the embeddings agree on Teichmüller lifts.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Polynomial IsLocalRing

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

variable {K L}
  {M : Type} [NormedField M] [IsUltrametricDist M] [Algebra K M] [NormSMulClass K M]

omit [IsUltrametricDist K] [IsUltrametricDist L] [IsUltrametricDist M] in
lemma emb_isometry (f : L →ₐ[K] M) : Isometry f := by
  have := LocalFld.finiteDimensional K L
  exact isometry_of_isAlgebraic f

omit [IsUltrametricDist K] [IsUltrametricDist L] [IsUltrametricDist M] in
lemma emb_norm (f : L →ₐ[K] M) (x : L) : ‖f x‖ = ‖x‖ :=
  (emb_isometry f).norm_map_of_map_zero (map_zero f) x

/-- Restriction of an embedding to integers. -/
@[expose] def embInt (f : L →ₐ[K] M) : integers L →ₐ[integers K] integers M where
  toFun x := ⟨f x, by rw [mem_integers, emb_norm]; exact x.prop⟩
  map_zero' := Subtype.ext (map_zero f)
  map_one' := Subtype.ext (map_one f)
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_mul' _ _ := Subtype.ext (map_mul f _ _)
  commutes' _ := Subtype.ext (f.commutes _)

lemma coe_embInt (f : L →ₐ[K] M) (x : integers L) : (embInt f x : M) = f x := rfl

instance (f : L →ₐ[K] M) : IsLocalHom (embInt f).toRingHom := by
  refine ⟨fun x hx => ?_⟩
  rw [integers.isUnit_iff, ← emb_norm f]
  exact integers.isUnit_iff.mp hx

section

variable (P : Type) [NontriviallyNormedField P] [LocalFld P] [IsUltrametricDist P]

omit [Algebra K M] [NormSMulClass K M] in
lemma depth_le_of_dvd {x y : integers M} (h : x ∣ y) :
    depth P (x : M) ≤ depth P (y : M) := by
  obtain ⟨z, rfl⟩ := h
  rw [depth_le_depth]
  change ‖(x : M) * z‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) z.prop

lemma pair_le_emb (f g : L →ₐ[K] M) (x : integers L) :
    pair P f g ≤ depth P (f x - g x) :=
  pair_le_depth_of_nonneg P x ((depth_nonneg P).mpr (embInt f x - embInt g x).prop)

theorem pair_gen (f g : L →ₐ[K] M) {x : integers L} (hx : IntegralGen K x) :
    pair P f g = depth P (f x - g x) := by
  refine (pair_le_emb P f g x).antisymm (le_pair P fun y => ?_)
  suffices embInt f x - embInt g x ∣ embInt f y - embInt g y from depth_le_of_dvd P this
  obtain ⟨Q, rfl⟩ := hx.exists_polynomial y
  rw [← aeval_algHom_apply, ← aeval_algHom_apply, aeval_def, aeval_def,
    ← eval_map, ← eval_map]
  exact sub_dvd_eval_sub _ _ _

lemma pair_pos_iff (f g : L →ₐ[K] M) :
    0 < pair P f g ↔ ∀ x : integers L, ‖f x - g x‖ < 1 := by
  constructor
  · exact fun h x => (depth_pos P).mp (h.trans_le (pair_le_emb P f g x))
  · obtain ⟨x, hx⟩ := exists_integralGen K L
    rw [pair_gen P f g hx, depth_pos]
    exact (· x)

lemma teich_eq_of_pair_pos {f g : L →ₐ[K] M} (h : 0 < pair P f g) (a : resField L) :
    f (teich L a) = g (teich L a) := by
  refine congrArg Subtype.val <| ((isTeich_teich a).map (embInt f).toRingHom).ext
    ((isTeich_teich a).map (embInt g).toRingHom) ?_
  rw [integers.residue_eq, dist_eq_norm_sub]
  exact (pair_pos_iff _ _ _).mp h _

theorem pair_unif {f g : L →ₐ[K] M} (h : 0 < pair P f g) {π : L} (hπ : IsUnif π) :
    pair P f g = depth P (f π - g π) := by
  obtain ⟨a, ha⟩ := exists_resField_gen K L
  rw [pair_gen P f g
    (IntegralGen.teich_add ha (π := ⟨π, hπ.mem_integers⟩) hπ)]
  change depth P (f (teich L a + π) - g (teich L a + π)) = _
  rw [map_add, map_add, teich_eq_of_pair_pos P h, add_sub_add_left_eq_sub]

end

lemma pair_extension
    (P : Type) [NontriviallyNormedField P] [LocalFld P] [IsUltrametricDist P]
    [Algebra P K] [NormSMulClass P K] (f g : L →ₐ[K] M) :
    pair K f g = ramIndex P K • pair P f g := by
  obtain ⟨x, hx⟩ := exists_integralGen K L
  rw [pair_gen P f g hx, pair_gen K f g hx, depth_extension P K]

lemma inv_ramIndex_le_pair {f g : L →ₐ[K] M} (h : 0 < pair K f g) :
    ((1 / (ramIndex K L : ℝ) : ℝ) : WithTop ℝ) ≤ pair K f g := by
  rw [pair_unif K h (isUnif_uniformizer _)]
  refine ((inv_ramIndex_le_depth K L).mpr (norm_uniformizer_lt_one L)).trans ?_
  rw [depth_le_depth]
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_neg, emb_norm, emb_norm, max_self]

theorem contact_gen (σ : Gal(L/K)) {x : integers L} (hx : IntegralGen K x) :
    contact σ = depth K (σ x - x) :=
  pair_gen K σ.toAlgHom (AlgHom.id K L) hx

theorem contact_unif {σ : Gal(L/K)} (h : σ ∈ inertia K L) {π : L} (hπ : IsUnif π) :
    contact σ = depth K (σ π - π) :=
  pair_unif K (f := σ.toAlgHom) (g := AlgHom.id K L)
    ((contact_pos_iff K L _).mpr h) hπ

end OAI.NumberTheory.Langlands.Ram
