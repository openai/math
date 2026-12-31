module

public import OAI.NumberTheory.Langlands.LatticeModifications.Projective
public import OAI.NumberTheory.Langlands.LatticeModifications.StepsScale
public import Mathlib.RingTheory.Length

/-!
# Return at a DVR leg Lemma return. In fact a local ring, leg with quotient a field.
Proof as there using colength symmetry, proved directly by length
additivity from a power of the reference lattice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Return

open scoped Pointwise
open Function Module

variable {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
  {L M N : Submodule R V}

/-- Ordinary colength when M ≤ L. -/
def colength (L M : Submodule R V) := length R (L ⧸ M.comap L.subtype)

lemma zero : colength L M = 0 ↔ L ≤ M := by
  rw [colength,length_eq_zero_iff]
  constructor
  · intro h x hx
    change (⟨x,hx⟩ : L) ∈ M.comap L.subtype
    exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim ..)
  · intro h
    have : M.comap L.subtype = ⊤ := top_unique fun x _ => h x.property
    rw [this]
    infer_instance

lemma of_surjection {S Q : Type} [CommRing S] [AddCommGroup Q] [Module S Q]
    {π : R →+* S} (h : Surjective π)
    (f : L →ₛₗ[π] Q) (hf : Surjective f) (he : ∀ x, f x = 0 ↔ (x:V) ∈ M) :
    colength L M = length S Q := by
  let := π.toAlgebra
  let := Module.compHom Q π
  have : IsScalarTower R S Q := ⟨fun r => mul_smul (π r)⟩
  let g : L →ₗ[R] Q := ⟨f.toAddHom,fun r x => f.map_smulₛₗ r x⟩
  have : g.ker = M.comap L.subtype := Submodule.ext he
  rw [colength,← this]
  exact (g.quotKerEquivOfSurjective hf).length_eq.trans
    (length_eq_of_surjective h)

lemma add (h : N ≤ M) (k : M ≤ L) :
    colength L N = colength M N + colength L M := by
  let D := N.comap L.subtype
  let f := D.mkQ.comp (Submodule.inclusion k)
  have h₁ : colength M N = length R f.range := by
    refine of_surjection (π:=RingHom.id R) surjective_id f.rangeRestrict (LinearMap.range_eq_top.mp f.range_rangeRestrict) ?_
    intro x; exact Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero D)

  let g := D.liftQ (M.comap L.subtype).mkQ
    (fun _ hx => (Submodule.Quotient.mk_eq_zero (M.comap L.subtype)).mpr (h hx))
  rw [h₁]
  refine length_eq_add_of_exact f.range.subtype g Subtype.val_injective ?_ ?_
  · exact Surjective.of_comp (g := D.mkQ) (M.comap L.subtype).mkQ_surjective
  intro x
  constructor
  · obtain ⟨x,rfl⟩ := D.mkQ_surjective x
    intro e
    have hx : (x:V) ∈ M := (Submodule.Quotient.mk_eq_zero (M.comap L.subtype)).mp e
    exact ⟨⟨_,⟨⟨_,hx⟩,rfl⟩⟩,rfl⟩
  · rintro ⟨⟨_,y,rfl⟩,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (M.comap L.subtype)).mpr y.property

variable {k : Type} [Field k] {z : R} {π : R →+* k} {n : ℕ}


lemma length_rank {Q : Type} [AddCommGroup Q] [Module k Q] (h : HasRank k Q n) :
    length k Q = n := by
  have := h.finite
  rw [length_eq_finrank,h.finrank]

lemma rank_one {Q : Type} [AddCommGroup Q] [Module k Q] (h : length k Q = 1) :
    HasRank k Q 1 := by
  have : IsSimpleModule k Q := length_eq_one_iff.mp h
  have : Module.Finite k Q := by infer_instance
  rw [length_eq_finrank] at h
  have : finrank k Q = 1 := by exact_mod_cast h
  simpa [this] using HasRank.of_basis (finBasis k Q)

lemma shrink_le (z : R) (L : Submodule R V) : z • L ≤ L := by
  rintro _ ⟨_, hx,rfl⟩
  exact L.smul_mem _ hx

lemma shrink (hz : Leg z π) (hl : IsLattice z n L) :
    colength L (z • L) = n := by
  refine (of_surjection hz.surjective (toChange π L) hz.surj_change ?_).trans
    (length_rank (hl.hasRank.baseChange (isBC_toChange ..)))
  intro x
  rw [hz.change_eq_zero]
  exact ⟨by rintro ⟨y,rfl⟩; exact ⟨_,y.2,rfl⟩,
    by rintro ⟨y,hy,e⟩; exact ⟨⟨y,hy⟩,Subtype.ext e⟩⟩

lemma shrink_lattice (hl : IsLattice z n L) (a : ℕ) :
    IsLattice z n (z ^ a • L) := by
  induction a with
  | zero => simpa
  | succ a ih => rw [pow_succ',mul_smul]; exact ih.smul

lemma shrink_fin (hz : Leg z π) (hl : IsLattice z n L) (a : ℕ) :
    colength L (z ^ a • L) ≠ ⊤ := by
  induction a with
  | zero => rw [pow_zero, one_smul,zero.mpr le_rfl]; simp
  | succ a ih =>
    rw [pow_succ',mul_smul,add (shrink_le ..) (shrink_le ..), shrink hz (shrink_lattice hl a)]
    simp [ih]

lemma together (hl : IsLattice z n L) (hm : IsLattice z n M) :
    ∃ a : ℕ, z ^ a • L ≤ M := by
  choose c hc using hm.spans
  obtain ⟨s,e⟩ := Module.Finite.iff_fg.mp hl.hasRank.finite
  refine ⟨s.sup c, ?_⟩
  let D := M.comap (LinearMap.lsmul R V (z ^ s.sup c))
  suffices h : L ≤ D by
    rintro _ ⟨x,hx,rfl⟩
    exact h hx
  rw [← e,Submodule.span_le]
  intro x hx
  change z ^ s.sup c • x ∈ M
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f:=c) hx)
  rw [ha,add_comm,pow_add,mul_smul]
  exact M.smul_mem _ (hc x)

lemma finite (hz : Leg z π) (hl : IsLattice z n L) (hm : IsLattice z n M) (h : M ≤ L) :
    colength L M ≠ ⊤ := by
  obtain ⟨a,h'⟩ := together hl hm
  intro e
  apply shrink_fin hz hl a
  rw [add h' h,e]
  simp

open IsLocalRing
variable [IsLocalRing R]

lemma ker (hz : Leg z π) : RingHom.ker π = maximalIdeal R :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π hz.surjective)

lemma mod_iff (hz : Leg z π) :
    IsModification z π 1 L M ↔ M ≤ L ∧ colength L M = 1 := by
  have key (hs : ∀ ⦃x : V⦄, x ∈ L → z • x ∈ M) :
      colength L M = length k (StepQuot π L M) :=
    of_surjection hz.surjective _ (surjective_stepQuot hz) (stepQuot_eq_zero hz hs)
  constructor
  · intro h
    exact ⟨h.le, by rw [key h.smul_mem,length_rank h.hasRank,Nat.cast_one]⟩
  rintro ⟨h,he⟩
  have hs : ∀ ⦃x : V⦄, x ∈ L → z • x ∈ M := by
    obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (length_eq_one_iff.mp he)
    have hi : Ideal.Quotient.mk I z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [eq_maximalIdeal hI,← ker hz]; exact hz.zero)
    intro x hx
    let y : L := ⟨x,hx⟩
    change z • y ∈ M.comap L.subtype
    suffices (M.comap L.subtype).mkQ (z • y) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mp this
    apply e.injective
    rw [map_smul,map_smul,map_zero,Algebra.smul_def]
    change Ideal.Quotient.mk I z * _ = _
    rw [hi,zero_mul]
  exact ⟨h,hs,rank_one ((key hs).symm.trans he)⟩


attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {σ : R ≃+* R} (f : V ≃ₛₗ[(σ : R →+* R)] V)

abbrev turn (L : Submodule R V) := L.map f.toLinearMap

lemma dvd (hz : Leg z π) (y : R) : z ∣ σ y ↔ z ∣ y := by
  let π' := π.comp (σ : R →+* R)
  have e : RingHom.ker π' = RingHom.ker π :=
    (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π'
      (hz.surjective.comp σ.surjective))).trans (ker hz).symm
  rw [← hz.kernel,← hz.kernel]
  change y ∈ RingHom.ker π' ↔ y ∈ RingHom.ker π
  rw [e]

lemma turn_shrink (hz : Leg z π) :
    turn f (z • L) = z • turn f L := by
  apply le_antisymm
  · obtain ⟨a,e⟩ := (dvd (σ:=σ) hz z).mpr dvd_rfl
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change f (z • x) ∈ _
    rw [f.map_smulₛₗ,show (σ : R →+* R) z = z*a from e,mul_smul]
    exact ⟨_,(turn f L).smul_mem _ ⟨_,hx,rfl⟩,rfl⟩
  · obtain ⟨y,e⟩ := σ.surjective z
    obtain ⟨a,ea⟩ := (dvd (σ:=σ) hz y).mp (by rw [e])
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨y • x, ?_,?_⟩
    · rw [ea,mul_smul]; exact ⟨_, L.smul_mem _ hx,rfl⟩
    · exact (f.map_smulₛₗ ..).trans (congrArg (· • f x) e)

lemma turn_lattice (hz : Leg z π) (hl : IsLattice z n L) :
    IsLattice z n (turn f L) where
  invertible := hl.invertible
  hasRank := by
    let e := f.submoduleMap L
    refine hl.hasRank.baseChange (f:=e.toLinearMap) ?_
    intro P _ _ g
    exact ⟨g.comp e.symm.toLinearMap,
      fun x => congrArg g (e.symm_apply_apply x),
      fun g' h => LinearMap.ext fun x =>
        (congrArg g' (e.apply_symm_apply x).symm).trans (h (e.symm x))⟩
  spans v := by
    obtain ⟨x,rfl⟩ := f.surjective v
    obtain ⟨a,ha⟩ := hl.spans x
    obtain ⟨y,e⟩ := σ.surjective z
    obtain ⟨b,hb⟩ := (dvd (σ:=σ) hz y).mp (by rw [e])
    refine ⟨a, y ^ a • x, ?_,?_⟩
    · rw [hb,mul_comm,mul_pow,mul_smul]; exact L.smul_mem _ ha
    · change f _ = _
      rw [f.map_smulₛₗ,map_pow,show (σ : R →+* R) y = z from e]

omit [IsLocalRing R] in
lemma colength_turn :
    colength L M = colength (turn f L) (turn f M) := by
  let D := (turn f M).comap (turn f L).subtype
  apply of_surjection (π:=(σ : R →+* R)) σ.surjective
    (D.mkQ.comp (f.submoduleMap L).toLinearMap)
    (D.mkQ_surjective.comp (f.submoduleMap L).surjective)
  intro x
  refine (Submodule.Quotient.mk_eq_zero D).trans ?_
  change f x ∈ turn f M ↔ _
  exact ⟨by rintro ⟨y,hy,e⟩; rwa [← f.injective e], fun hx => ⟨_,hx,rfl⟩⟩

variable (hz : Leg z π) (hr : IsLattice z n N) (he : turn f N = N)
    (hl : IsLattice z n L)
include hz hr he hl

lemma colengths :
    colength L (L ⊓ turn f L) = colength (turn f L) (L ⊓ turn f L) := by
  have fixed (a : ℕ) : turn f (z ^ a • N) = z ^ a • N := by
    induction a with
    | zero => simpa
    | succ a ih => rw [pow_succ',mul_smul,turn_shrink f hz,ih]
  obtain ⟨a,h⟩ := together hr hl
  have h' : z ^ a • N ≤ turn f L :=
    (fixed a).ge.trans (Submodule.map_mono h)
  have e := colength_turn (L:=L) (M:=z ^ a • N) f
  have fin := finite hz hl (shrink_lattice hr a) h
  rw [add (le_inf h h') inf_le_left] at e fin
  rw [fixed,add (le_inf h h') inf_le_right] at e
  apply ENat.add_right_injective_of_ne_top _ e
  exact fun g => fin (by rw [g]; simp)

/-- Return criterion, existence and uniqueness packaged as an iff
for each candidate. See also `turn_lattice`. -/
theorem criterion (hne : turn f L ≠ L) :
    (IsLattice z n M ∧ IsModification z π 1 L M ∧ IsModification z π 1 (turn f L) M) ↔
    colength L (L ⊓ turn f L) = 1 ∧ M = L ⊓ turn f L := by
  have e := colengths f hz hr he hl
  constructor
  · rintro ⟨_,h,k⟩
    have m := le_inf h.le k.le
    have ne : colength L (L ⊓ turn f L) ≠ 0 := by
      intro a
      exact hne (le_antisymm ((zero.mp (e.symm.trans a)).trans inf_le_left)
        ((zero.mp a).trans inf_le_right))
    have t := ((mod_iff hz).mp h).2
    rw [add m inf_le_left] at t
    have g : colength L (L ⊓ turn f L) = 1 :=
      le_antisymm (t ▸ le_add_self ..) (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ne))
    refine ⟨g, m.antisymm (zero.mp ?_)⟩
    rw [g] at t
    exact ENat.add_left_injective_of_ne_top (by simp) (t.trans (zero_add _).symm)
  · rintro ⟨c,rfl⟩
    have h := (mod_iff hz).mpr ⟨inf_le_left,c⟩
    exact ⟨h.isLattice hz hl, h, (mod_iff hz).mpr ⟨inf_le_right,e.symm.trans c⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Return
