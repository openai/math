module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.UnitSequence
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Edge
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Normal form comparison to the intrinsic definition

With V sufficiently negative, get existence and uniqueness of filtered
lift, its dR rationality, existence of real lift, and a normal form of
the sequence for any value of its regulator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix RegEdge

variable {I : Type*} {n e : Type} [DecidableEq n] [Fintype n] [DecidableEq e] [Fintype e]

namespace UnitSequence

/-- The standard extension. -/
def affine (V : RSys ⊥ I n) (u : n → ℂ) (t : I → n → ℂ) :
    UnitSequence V (V.affineExtension u t) :=
  ⟨affIncl n, affProj n, injective_affIncl, exact_affIncl_affProj,
    surjective_affProj, hom_affIncl .., hom_affProj ..⟩

variable {V : RSys ⊥ I n} {E : RSys ⊥ I e} {h : HT → I} (S : UnitSequence V E)

theorem exists_value_of_lifts {a b}
    (ha : S.FilteredLift h a) (hb : S.RealLift b) :
    ∃ u, S.HasValue h u := by
  have hz : S.π *ᵥ ((E.P⁻¹).val *ᵥ a - b) = 0 := by
    have := ha.1
    rw [dR, unit_P, Units.val_one, Matrix.one_mul] at this
    rw [mulVec_sub, mulVec_mulVec, this, hb.1, sub_self]
  obtain ⟨u,hu⟩ := (S.exactness _).mp hz
  exact ⟨u,a,b,ha,hb,hu⟩

theorem hasValue_iff (u) :
    S.HasValue h u ↔ ∃ b, S.RealLift b ∧ S.ι *ᵥ u + b ∈ E.F h 0 := by
  constructor
  · rintro ⟨a,b,ha,hb,hu⟩
    obtain ⟨x,hx,rfl⟩ := ha.2
    refine ⟨b,hb,?_⟩
    change S.ι *ᵥ u = (E.P⁻¹).val *ᵥ (E.P.val *ᵥ x) - b at hu
    rwa [hu, sub_add_cancel, mulVec_mulVec, Units.inv_mul, one_mulVec]
  · rintro ⟨b,hb,hf⟩
    refine ⟨E.P.val *ᵥ (S.ι *ᵥ u + b), b, ⟨?_, _, hf, rfl⟩, hb, ?_⟩
    · rw [dR, unit_P, Units.val_one, Matrix.one_mul, ← mulVec_mulVec,
        mulVec_mulVec (S.ι *ᵥ u + b), Units.inv_mul, one_mulVec, mulVec_add,
        hb.1, (S.exactness _).mpr ⟨u,rfl⟩, zero_add]
    · rw [mulVec_mulVec, Units.inv_mul, one_mulVec, add_sub_cancel_right]

variable {S}

theorem HasValue.shift {u v} (hu : S.HasValue h u)
    (r : IsRationalPoint ℚ v) (rv : (V.jump ccGal).val *ᵥ v = v) :
    S.HasValue h (u + v) := by
  rw [hasValue_iff] at *
  obtain ⟨b,hb,hf⟩ := hu
  refine ⟨b - S.ι *ᵥ v, ⟨?_, fun σ hσ => by
    rw [twist_sub, hb.2.1 σ hσ, S.hom_ι.rat.mulVec r σ hσ], ?_⟩, ?_⟩
  · rw [mulVec_sub, hb.1, (S.exactness _).mpr ⟨v,rfl⟩, sub_zero]
  · rw [mulVec_sub, hb.2.2]
    congr 1
    exact (S.hom_ι.gen_mulVec (JumpGen I ccGal) v).symm.trans (congrArg _ rv)
  · rwa [mulVec_add, add_assoc, add_sub_cancel]

/-- Centering and reality imply the value of a standard extension. -/
theorem affine_hasValue {u} {t : I → n → ℂ}
    (hc : ∀ i, t (h i) = u - (V.T (h i)).val *ᵥ u)
    (hr : (V.jump ccGal).val *ᵥ twist ccGal u = u) :
    (affine V u t).HasValue h u := by
  rw [hasValue_iff]
  refine ⟨affVec 0 1, ⟨affProj_mulVec _, ?_, ?_⟩, ?_⟩
  · intro σ _
    rw [twist_affVec, twist_zero, map_one]
  · rw [affineExtension_jump, glAffine_mulVec, hr, sub_self, mulVec_zero, smul_zero, add_zero]
  · apply hodgePiece_le_F _ _ 0
    apply mem_hodgePiece_zero_iff.mpr
    intro i
    rw [affine, affIncl_mulVec, affVec_add, add_zero, zero_add, affineExtension_T,
      glAffine_mulVec, hc, one_smul, add_sub_cancel]

variable (V E h) in
/-- Settings for existence and well-definedness. -/
structure Regular : Prop where
  exV : V.Exhausts h
  exE : E.Exhausts h
  negative : V.F h 0 = ⊥
  defined : DefinedOver (⊥ : IntermediateField ℚ ℂ) (SetLike.coe (E.FdR h 0))
  real : IsRationalPoint ℚ (E.jump ccGal).val

namespace Regular

variable (r : Regular V E h) (S)

/-- Turn the extension into the trivial pull-push problem, for fluid
existence and uniqueness of lifts. -/
private def edge : RegEdge V E (unit ⊥ I) V h where
  f := S.ι
  g := S.π
  h := 1
  top := 1
  hom_f := S.hom_ι
  hom_g := S.hom_π
  hom_h := V.isHom_id
  exactness := S.exactness
  surj x := ⟨x, one_mulVec _⟩
  kills_ker x hx := (one_mulVec _).trans (S.inj (hx.trans (mulVec_zero _).symm))
  rat_top := by intro σ _; exact funext fun _ => map_one σ
  fixed i := by rw [unit_gen, Units.val_one, one_mulVec]
  liftable := S.surj 1
  exhaust_A := r.exV
  exhaust_B := r.exE
  negative_A := r.negative
  defined_B := r.defined
  real_B := r.real

include r

theorem realLift : ∃ b, S.RealLift b :=
  (r.edge S).exists_blift

private theorem filter_iff (a) :
    S.FilteredLift h a ↔ a = E.P.val *ᵥ (r.edge S).flift := by
  obtain ⟨x,rfl⟩ := (mbij_gl E.P).surjective a
  rw [FilteredLift, dR, unit_P, Units.val_one, Matrix.one_mul,
    ← mulVec_mulVec, mulVec_mulVec x, Units.inv_mul, one_mulVec,
    (mbij_gl E.P).injective.eq_iff]
  constructor
  · rintro ⟨e,y,hy,he⟩
    exact (r.edge S).flift_unique ((mbij_gl E.P).injective he ▸ hy) e
  · rintro rfl
    exact ⟨(r.edge S).g_flift, _, (r.edge S).flift_mem, rfl⟩

theorem filteredLift : ∃! a, S.FilteredLift h a := by
  simp only [r.filter_iff S]; exact existsUnique_eq

theorem rat {a} (ha : S.FilteredLift h a) : IsRationalPoint ℚ a := by
  obtain rfl := (r.filter_iff S _).mp ha
  intro σ _
  rw [twist_matrix_mulVec]
  refine Eq.trans ?_ (congrArg _ ((r.edge S).flift_jump σ))
  rw [mulVec_mulVec, ← Units.val_mul, P_mul_jump]; rfl

theorem value : ∃ u, S.HasValue h u := by
  obtain ⟨_,ha⟩ := (r.filteredLift S).exists
  obtain ⟨_,hb⟩ := r.realLift S
  exact S.exists_value_of_lifts ha hb

variable {S}

private theorem lift_val {u} (hu : S.HasValue h u) :
    ∃ b, S.RealLift b ∧ S.ι *ᵥ u + b = (r.edge S).flift := by
  obtain ⟨a,b,ha,hb,e⟩ := hu
  refine ⟨b,hb,?_⟩
  rw [e, sub_add_cancel, (r.filter_iff S _).mp ha, mulVec_mulVec, Units.inv_mul, one_mulVec]

private theorem jump_val {u b} (hb : S.RealLift b)
    (e : S.ι *ᵥ u + b = (r.edge S).flift) (σ : GalC) :
    S.ι *ᵥ (u - (V.jump σ).val *ᵥ twist σ u) =
      (E.jump σ).val *ᵥ b - b := by
  have a := (r.edge S).flift_jump σ
  rw [← e, twist_add, twist_matrix_mulVec, S.hom_ι.rat σ (.rat _),
    hb.2.1 σ (.rat _), mulVec_add] at a
  rw [mulVec_sub]
  have q := S.hom_ι.gen_mulVec (JumpGen I σ) (twist σ u)
  change _ *ᵥ ((V.jump σ).val *ᵥ _) = (E.jump σ).val *ᵥ _ at q
  rw [q, sub_eq_sub_iff_add_eq_add, ← a, add_comm]

theorem real_value {u} (hu : S.HasValue h u) :
    (V.jump ccGal).val *ᵥ twist ccGal u = u := by
  obtain ⟨_,hb,e⟩ := r.lift_val hu
  refine (sub_eq_zero.mp (S.inj ?_)).symm
  rw [r.jump_val hb e, hb.2.2, sub_self, mulVec_zero]

/-- Every value places the whole extension in affine normal form:
`F` carries the normal form isomorphically to the given extension. -/
theorem normal {u} (hu : S.HasValue h u) :
    ∃ t : I → n → ℂ, (∀ i, t (h i) = u - (V.T (h i)).val *ᵥ u) ∧
    ∃ F, (V.affineExtension u t).IsHom E F ∧ Function.Bijective F.mulVec ∧
      F * affIncl n = S.ι ∧ S.π * F = affProj n := by
  obtain ⟨b,hb,e⟩ := r.lift_val hu
  choose t ht using fun i : I =>
    (S.exactness ((E.T i).val *ᵥ b - b)).mp (by
      have v := S.hom_π.gen_mulVec (.inl i) b
      rw [hb.1, unit_gen, Units.val_one, one_mulVec, gen_inl] at v
      rw [mulVec_sub, hb.1, v, sub_self])
  let F := fromCols S.ι (replicateCol Unit b)
  have eq (x) (y) : F *ᵥ affVec x y = S.ι *ᵥ x + y • b := by
    unfold F
    rw [fromCols_mulVec]
    change S.ι *ᵥ x + (replicateCol Unit b) *ᵥ (fun _ => y) = _
    congr 1
    ext; simp [mulVec, dotProduct, mul_comm]
  have π (x) (y) : S.π *ᵥ (F *ᵥ affVec x y) = (fun _ => y) := by
    rw [eq, mulVec_add, mulVec_smul, hb.1,
      (S.exactness _).mpr ⟨x,rfl⟩, zero_add]
    ext; simp
  refine ⟨t, ?_, F, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    have z := mem_hodgePiece_zero_iff.mp (r.edge S).flift_piece i
    have q := S.hom_ι.gen_mulVec (.inl (h i)) u
    rw [gen_inl, gen_inl] at q
    apply S.inj
    rw [ht, mulVec_sub, q, sub_eq_sub_iff_add_eq_add, add_comm, ← mulVec_add, e, z]
  · refine isHom_iff_gen.mpr ⟨?_, fun i => ?_⟩
    · intro σ hσ
      ext k j
      cases j
      · rename_i j
        exact congrArg (fun M : Matrix _ n ℂ => M k j) (S.hom_ι.rat σ hσ)
      · exact congrFun (hb.2.1 σ hσ) k
    · obtain ⟨z,hz,hg⟩ :
          ∃ z, S.ι *ᵥ z = (E.gen i).val *ᵥ b - b ∧
          (V.affineExtension u t).gen i = glAffine (V.gen i) z := by
        rcases i with i | ⟨σ,_⟩
        · exact ⟨_, ht i, rfl⟩
        · exact ⟨_, r.jump_val hb e σ, affineExtension_jump ..⟩
      refine Matrix.mulVec_injective (funext fun x => ?_)
      obtain ⟨x,y,rfl⟩ := affVec_surj x
      rw [← mulVec_mulVec, ← mulVec_mulVec, eq, hg, glAffine_mulVec, eq,
        mulVec_add, mulVec_smul, hz, S.hom_ι.gen_mulVec, add_assoc, ← smul_add,
        sub_add_cancel, mulVec_add, mulVec_smul]
  · intro x y g
    obtain ⟨x,p,rfl⟩ := affVec_surj x
    obtain ⟨y,q,rfl⟩ := affVec_surj y
    have g' := congrArg S.π.mulVec g
    rw [π, π] at g'
    obtain rfl : p = q := congrFun g' ()
    rw [eq, eq] at g
    rw [S.inj (add_right_cancel g)]
  · intro x
    let p := (S.π *ᵥ x) ()
    obtain ⟨y,hy⟩ := (S.exactness (x - p • b)).mp (by
      rw [mulVec_sub, mulVec_smul, hb.1, sub_eq_zero]; ext; simp [p])
    exact ⟨affVec y p, by rw [eq, hy, sub_add_cancel]⟩
  · refine Matrix.mulVec_injective (funext fun x => ?_)
    rw [← mulVec_mulVec, affIncl_mulVec, eq, zero_smul, add_zero]
  · refine Matrix.mulVec_injective (funext fun z => ?_)
    obtain ⟨_,_,rfl⟩ := affVec_surj z
    rw [← mulVec_mulVec, π, affProj_mulVec]; rfl

end Regular
end UnitSequence
end OAI.NumberTheory.Transcendence.Groups.RSys
