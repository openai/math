module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Transfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Pi

/-!
# Products on the full band and on restrictions

Following *Arithmetic estimates* and *p-adic Schanuel*;  API patterned also on
`LimitStates` and `StateSpace` (modified).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates
open scoped Alphabet

variable [Digit] {α : Type}

namespace Region

/-- Common-band relabel. -/
def permLabels (R : Region) {I J : Type} (e : I ≃ J) :
    Labels (R.all I) ≃+ Labels (R.all J) :=
  (R.all J).relabel e

/-- Common-band row division. -/
def rowsLabels (R : Region) (J I : Type) :
    Labels (R.all (J × I)) ≃+ (J → Labels (R.all I)) :=
  (R.all (J × I)).rows

/-- Common-band division in two blocks. -/
def sumLabels (R : Region) (I J : Type) :
    Labels (R.all (I ⊕ J)) ≃+ (Labels (R.all I) × Labels (R.all J)) :=
  (R.all (I ⊕ J)).divide

/-- Two blocks (complex). -/
def sumCLabels (R : Region) (I J : Type) :
    Labels (R.all ((I ⊕ J) × Bool)) ≃+
    (Labels (R.all (I × Bool)) × Labels (R.all (J × Bool))) :=
  (R.permLabels (Equiv.sumProdDistrib I J Bool).symm).symm.trans (R.sumLabels ..)

/-- Rows (complex). -/
def rowsCLabels (R : Region) (J I : Type) :
    Labels (R.all ((J × I) × Bool)) ≃+ (J → Labels (R.all (I × Bool))) :=
  (R.permLabels (Equiv.prodAssoc J I Bool).symm).symm.trans (R.rowsLabels ..)

/-- Family of complex wires. -/
def familyCLabels (R : Region) (J : Type) :
    Labels (R.all (J × Bool)) ≃+ (J → Labels (R.all (Unit × Bool))) :=
  (R.permLabels ((Equiv.prodPUnit J).prodCongr (Equiv.refl Bool))).symm.trans (R.rowsCLabels ..)

lemma permLabels_symm_apply (R : Region) {I J : Type} (e : I ≃ J)
    (x : Labels (R.all J)) (i : I) :
    ((R.permLabels e).symm x i : Word R) = x (e i) := rfl

lemma familyCLabels_apply (R : Region) {J : Type} (x : Labels (R.all (J × Bool)))
    (j : J) (p : Unit × Bool) :
    (R.familyCLabels J x j p : Word R) = x (j,p.2) := rfl

end Region

variable [FullBand.Core] {B : Batch α} [B.VanishingBatch] {t : Therm}

namespace FullBand

omit [B.VanishingBatch] in
private lemma collapse {X Y Z : α → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]
    (a : Obj B X) (e : ∀ i, X i ≃+ Y i) (d : ∀ i, Y i ≃+ Z i) :
    (a.relabel (fun i => (e i).toEquiv)).relabel (fun i => (d i).toEquiv) =
      a.relabel (fun i => ((e i).trans (d i)).toEquiv) :=
  (Obj.relabel_trans (Scale.QuasiAdditiveEquiv.addEquiv e) (Scale.QuasiAdditiveEquiv.addEquiv d) a).symm

variable [StateSpace.TensorFacts]

section

variable {I J : Type} [Finite I] [Finite J]

lemma restrict_reindex (e : I ≃ J) (a : FullBand B t I) (K) :
    (a.reindex e).restrict K =
      (a.restrict (fun i => (K i).pull e)).relabel (fun i => ((K i).relabel e).toEquiv) := by
  apply ((a.shows.reindex e).restrict K).unique
    ((a.shows.restrict (fun i => (K i).pull e)).run (fun i => (K i).relabel e))
  exact funext fun i => StateSpace.restrict_reindex e (a.rep i) (K i)

lemma restrict_tensor (a : FullBand B t I) (b : FullBand B t J) (K) :
    (a.tensor b).restrict K =
      ((a.restrict (fun i => (K i).pull Sum.inl)).pack
        (b.restrict (fun i => (K i).pull Sum.inr))).relabel
          (fun i => (K i).divide.symm.toEquiv) := by
  apply ((a.shows.tensor b.shows).restrict K).unique
    (((a.shows.restrict (fun i => (K i).pull Sum.inl)).pack
      (b.shows.restrict (fun i => (K i).pull Sum.inr))).run
        (fun i => (K i).divide.symm))
  exact funext fun i => StateSpace.restrict_tensor (a.rep i) (b.rep i) (K i)

lemma restrict_pile (a : J → FullBand B t I) (K) :
    (pile a).restrict K =
      (Obj.packPi fun j => (a j).restrict (fun i => (K i).pull (Prod.mk j))).relabel
        (fun i => (K i).rows.symm.toEquiv) := by
  apply ((BandFamily.Shows.pile fun j => (a j).shows).restrict K).unique
    ((Raw.Shows.packPi fun j => (a j).shows.restrict (fun i => (K i).pull (Prod.mk j))).run
      (fun i => (K i).rows.symm))
  exact funext fun i => StateSpace.restrict_pile (fun j => (a j).rep i) (K i)

lemma onBand_reindex (e : I ≃ J) (a : FullBand B t I) (K) :
    (a.reindex e).onBand K =
      (a.onBand K).relabel (fun i => ((K i).permLabels e).toEquiv) :=
  restrict_reindex ..

lemma onBand_tensor (a : FullBand B t I) (b : FullBand B t J) (K) :
    (a.tensor b).onBand K =
      ((a.onBand K).pack (b.onBand K)).relabel (fun i => ((K i).sumLabels I J).symm.toEquiv) :=
  restrict_tensor ..

lemma onBand_pile (a : J → FullBand B t I) (K) :
    (pile a).onBand K =
      (Obj.packPi fun j => (a j).onBand K).relabel
        (fun i => ((K i).rowsLabels J I).symm.toEquiv) :=
  restrict_pile ..

lemma onBand_ctensor (a : ComplexBand B t I) (b : ComplexBand B t J) (K) :
    (a.ctensor b).onBand K =
      ((a.onBand K).pack (b.onBand K)).relabel
        (fun i => ((K i).sumCLabels I J).symm.toEquiv) := by
  rw [ctensor_eq, onBand_reindex, onBand_tensor, collapse]
  rfl

lemma onBand_cpile (a : J → ComplexBand B t I) (K) :
    (cpile a).onBand K =
      (Obj.packPi fun j => (a j).onBand K).relabel
        (fun i => ((K i).rowsCLabels J I).symm.toEquiv) := by
  rw [cpile_eq, onBand_reindex, onBand_pile, collapse]
  rfl

lemma onBand_cfamily (a : J → ComplexBand B t Unit) (K) :
    (cfamily a).onBand K =
      (Obj.packPi fun j => (a j).onBand K).relabel
        (fun i => ((K i).familyCLabels J).symm.toEquiv) := by
  rw [cfamily_eq, creindex_eq, onBand_reindex, onBand_cpile, collapse]
  rfl

end

def fullRows (J I : Type) (p : α × ℕ) :
    FullLabels (J × I) p ≃+ (J → FullLabels I p) :=
  (Region.radius p.2).rowsLabels J I

def fullCRows (J I : Type) (p : α × ℕ) :
    FullLabels ((J × I) × Bool) p ≃+ (J → FullLabels (I × Bool) p) :=
  (Region.radius p.2).rowsCLabels J I

def fullCFamily (J : Type) (p : α × ℕ) :
    FullLabels (J × Bool) p ≃+ (J → FullLabels (Unit × Bool) p) :=
  (Region.radius p.2).familyCLabels J

def fullCDivision (I J : Type) (p : α × ℕ) :
    FullLabels ((I ⊕ J) × Bool) p ≃+
      (FullLabels (I × Bool) p × FullLabels (J × Bool) p) :=
  (Region.radius p.2).sumCLabels I J

section
variable {I J : Type} [Finite I] [Finite J]

lemma fullIn_pile (a : J → FullBand B t I) (u) :
    (pile a).fullIn u =
      (Obj.packPi fun j => (a j).fullIn u).relabel
        (fun i => (fullRows J I i).symm.toEquiv) := by
  apply ((BandFamily.Shows.pile fun j => (a j).shows).fullIn u).unique
    ((Raw.Shows.packPi fun j => (a j).shows.fullIn u).run
      (fun i => (fullRows J I i).symm))
  exact funext fun i => StateSpace.restrict_pile (fun j => (a j).rep i.1) (radial i.2)

omit [StateSpace.TensorFacts] in
lemma fullIn_ctensor (a : ComplexBand B t I) (b : ComplexBand B t J) (u) :
    (a.ctensor b).fullIn u =
      ((a.fullIn u).pack (b.fullIn u)).relabel
        (fun i => (fullCDivision I J i).symm.toEquiv) := by
  rw [ctensor_eq, fullIn_reindex, fullIn_tensor]
  exact collapse _ (fun i => (fullDivision (I × Bool) (J × Bool) i).symm)
    (fullRelabel (Equiv.sumProdDistrib I J Bool).symm)

lemma fullIn_cpile (a : J → ComplexBand B t I) (u) :
    (cpile a).fullIn u =
      (Obj.packPi fun j => (a j).fullIn u).relabel
        (fun i => (fullCRows J I i).symm.toEquiv) := by
  rw [cpile_eq, fullIn_reindex, fullIn_pile, collapse]
  rfl

lemma fullIn_cfamily (a : J → ComplexBand B t Unit) (u) :
    (cfamily a).fullIn u =
      (Obj.packPi fun j => (a j).fullIn u).relabel
        (fun i => (fullCFamily J i).symm.toEquiv) := by
  rw [cfamily_eq, creindex_eq, fullIn_reindex, fullIn_cpile, collapse]
  rfl

lemma full_pile (a : J → FullBand B t I) :
    (pile a).full =
      (Obj.packPi fun j => (a j).full).relabel
        (fun i => (fullRows J I i).symm.toEquiv) := by
  simpa using fullIn_pile a default

omit [StateSpace.TensorFacts] in
lemma full_ctensor (a : ComplexBand B t I) (b : ComplexBand B t J) :
    (a.ctensor b).full =
      (a.full.pack b.full).relabel
        (fun i => (fullCDivision I J i).symm.toEquiv) := by
  simpa using fullIn_ctensor a b default

lemma full_cpile (a : J → ComplexBand B t I) :
    (cpile a).full =
      (Obj.packPi fun j => (a j).full).relabel
        (fun i => (fullCRows J I i).symm.toEquiv) := by
  simpa using fullIn_cpile a default

lemma full_cfamily (a : J → ComplexBand B t Unit) :
    (cfamily a).full =
      (Obj.packPi fun j => (a j).full).relabel
        (fun i => (fullCFamily J i).symm.toEquiv) := by
  simpa using fullIn_cfamily a default

lemma length_reindex (e : I ≃ J) (a : FullBand B t I) :
    (a.reindex e).length = a.length := by
  rw [← (a.shows.reindex e).length, ← a.shows.length]
  simp [BandFamily.length, BandFamily.reindex, StateSpace.length_reindex]

lemma sq_reindex (e : I ≃ J) (a b : FullBand B t I) :
    (a.reindex e).sq (b.reindex e) = a.sq b := by
  rw [← (a.shows.reindex e).sq (b.shows.reindex e), ← a.shows.sq b.shows]
  simp [BandFamily.sq, BandFamily.reindex, (StateSpace.isometry_reindex e).dist_eq]

lemma length_tensor (a : FullBand B t I) (b : FullBand B t J) :
    (a.tensor b).length = a.length + b.length := by
  rw [← (a.shows.tensor b.shows).length, ← a.shows.length, ← b.shows.length]
  simp only [BandFamily.length, BandFamily.tensor, ← Scale.eval_add]
  exact B.eval_congr ((a.live_rep.localized.and b.live_rep.localized).mono
    fun _ h => StateSpace.length_tensor h.1 h.2)

lemma sq_tensor (a a' : FullBand B t I) (b b' : FullBand B t J) :
    (a.tensor b).sq (a'.tensor b') = a.sq a' + b.sq b' := by
  rw [← (a.shows.tensor b.shows).sq (a'.shows.tensor b'.shows),
    ← a.shows.sq a'.shows, ← b.shows.sq b'.shows]
  simp only [BandFamily.sq, BandFamily.tensor, StateSpace.sq_tensor, Scale.eval_add]

lemma length_ctensor (a : ComplexBand B t I) (b : ComplexBand B t J) :
    (a.ctensor b).length = a.length + b.length := by
  rw [ctensor_eq, length_reindex, length_tensor]

lemma sq_ctensor (a a' : ComplexBand B t I) (b b' : ComplexBand B t J) :
    (a.ctensor b).sq (a'.ctensor b') = a.sq a' + b.sq b' := by
  rw [ctensor_eq, ctensor_eq, sq_reindex, sq_tensor]

end

variable {I J : Type} [Finite I]

section

variable [Fintype J]

lemma length_pile (a : J → FullBand B t I) :
    (pile a).length = ∑ j, (a j).length := by
  rw [← (BandFamily.Shows.pile fun j => (a j).shows).length]
  simp only [BandFamily.length, BandFamily.pile, FullBand.length, ← Scale.eval_finsetSum]
  have h : ∀ᶠ i in B.U, ∀ j, ((a j).rep i).Localized :=
    eventually_all.mpr fun j => (a j).live_rep.localized
  exact B.eval_congr (h.mono fun _ hi => StateSpace.length_pile hi)

lemma sq_pile (a b : J → FullBand B t I) :
    (pile a).sq (pile b) = ∑ j, (a j).sq (b j) := by
  rw [← (BandFamily.Shows.pile fun j => (a j).shows).sq (BandFamily.Shows.pile fun j => (b j).shows)]
  simp only [BandFamily.sq, BandFamily.pile, FullBand.sq, StateSpace.sq_pile, Scale.eval_finsetSum]

lemma Dshift_pile (a b : J → FullBand B t I) {s} (hs : 0 ≤ s) :
    (pile a).Dshift s (pile b) = ∑ j, (a j).Dshift s (b j) := by
  have q : B.deep.QuasiAdditiveEquiv (fun i => (fullRows J I i).symm.toEquiv) :=
    Scale.QuasiAdditiveEquiv.addEquiv _
  rw [← B.below_eq, ← full_Dshift _ _ hs, full_pile, full_pile,
    ← Obj.relabel_shift q, Obj.shift_packPi, Obj.D_relabel q, Obj.D_packPi, map_sum]
  simp only [full_Dshift _ _ hs]

lemma D_pile (a b : J → FullBand B t I) :
    (pile a).D (pile b) = ∑ j, (a j).D (b j) :=
  Dshift_pile a b le_rfl

end

section
variable [Finite J]

lemma pile_le_iff {a b : J → FullBand B t I} :
    pile a ≤ pile b ↔ ∀ j, a j ≤ b j := by
  rw [← full_le_full, full_pile, full_pile,
    Obj.relabel_le_relabel (Scale.QuasiAdditiveEquiv.addEquiv _), Obj.packPi_le_iff]
  simp only [full_le_full]

lemma pile_inf (a b : J → FullBand B t I) :
    pile (fun j => a j ⊓ b j) = pile a ⊓ pile b := by
  apply full_injective
  simp only [full_pile, full_inf, Obj.packPi_inf, Obj.relabel_inf (Scale.QuasiAdditiveEquiv.addEquiv _)]

lemma pile_sup (a b : J → FullBand B t I) :
    pile (fun j => a j ⊔ b j) = pile a ⊔ pile b := by
  apply full_injective
  simp only [full_pile, full_sup, Obj.packPi_sup, Obj.relabel_sup (Scale.QuasiAdditiveEquiv.addEquiv _)]

end

section

lemma length_family [Fintype J] (a : J → FullBand B t Unit) :
    (family a).length = ∑ j, (a j).length := by
  simp only [family_eq, length_reindex, length_pile]

lemma sq_family [Fintype J] (a b : J → FullBand B t Unit) :
    (family a).sq (family b) = ∑ j, (a j).sq (b j) := by
  simp only [family_eq, sq_reindex, sq_pile]

lemma Dshift_family [Fintype J] (a b : J → FullBand B t Unit) {s} (hs : 0 ≤ s) :
    (family a).Dshift s (family b) = ∑ j, (a j).Dshift s (b j) := by
  simp only [family_eq, Dshift_reindex _ _ _ hs, Dshift_pile _ _ hs]

lemma D_family [Fintype J] (a b : J → FullBand B t Unit) :
    (family a).D (family b) = ∑ j, (a j).D (b j) := by
  simp only [family_eq, D_reindex, D_pile]

variable [Finite J]

lemma family_le_iff {a b : J → FullBand B t Unit} :
    family a ≤ family b ↔ ∀ j, a j ≤ b j := by
  simp only [family_eq, reindex_le_reindex, pile_le_iff]

lemma family_inf (a b : J → FullBand B t Unit) :
    family (fun j => a j ⊓ b j) = family a ⊓ family b := by
  simp only [family_eq, pile_inf, reindex_inf]

lemma family_sup (a b : J → FullBand B t Unit) :
    family (fun j => a j ⊔ b j) = family a ⊔ family b := by
  simp only [family_eq, pile_sup, reindex_sup]

end

section

lemma length_cpile [Fintype J] (a : J → ComplexBand B t I) :
    (cpile a).length = ∑ j, (a j).length := by
  simp only [cpile_eq, length_reindex, length_pile]

lemma sq_cpile [Fintype J] (a b : J → ComplexBand B t I) :
    (cpile a).sq (cpile b) = ∑ j, (a j).sq (b j) := by
  simp only [cpile_eq, sq_reindex, sq_pile]

lemma Dshift_cpile [Fintype J] (a b : J → ComplexBand B t I) {s} (hs : 0 ≤ s) :
    (cpile a).Dshift s (cpile b) = ∑ j, (a j).Dshift s (b j) := by
  simp only [cpile_eq, Dshift_reindex _ _ _ hs, Dshift_pile _ _ hs]

lemma D_cpile [Fintype J] (a b : J → ComplexBand B t I) :
    (cpile a).D (cpile b) = ∑ j, (a j).D (b j) := by
  simp only [cpile_eq, D_reindex, D_pile]

variable [Finite J]

lemma cpile_le_iff {a b : J → ComplexBand B t I} :
    cpile a ≤ cpile b ↔ ∀ j, a j ≤ b j := by
  simp only [cpile_eq, reindex_le_reindex, pile_le_iff]

lemma cpile_inf (a b : J → ComplexBand B t I) :
    cpile (fun j => a j ⊓ b j) = cpile a ⊓ cpile b := by
  simp only [cpile_eq, pile_inf, reindex_inf]

lemma cpile_sup (a b : J → ComplexBand B t I) :
    cpile (fun j => a j ⊔ b j) = cpile a ⊔ cpile b := by
  simp only [cpile_eq, pile_sup, reindex_sup]

end

section

lemma length_cfamily [Fintype J] (a : J → ComplexBand B t Unit) :
    (cfamily a).length = ∑ j, (a j).length := by
  simp only [cfamily_eq, creindex_eq, length_reindex, length_cpile]

lemma sq_cfamily [Fintype J] (a b : J → ComplexBand B t Unit) :
    (cfamily a).sq (cfamily b) = ∑ j, (a j).sq (b j) := by
  simp only [cfamily_eq, creindex_eq, sq_reindex, sq_cpile]

lemma Dshift_cfamily [Fintype J] (a b : J → ComplexBand B t Unit) {s} (hs : 0 ≤ s) :
    (cfamily a).Dshift s (cfamily b) = ∑ j, (a j).Dshift s (b j) := by
  simp only [cfamily_eq, creindex_eq, Dshift_reindex _ _ _ hs, Dshift_cpile _ _ hs]

lemma D_cfamily [Fintype J] (a b : J → ComplexBand B t Unit) :
    (cfamily a).D (cfamily b) = ∑ j, (a j).D (b j) := by
  simp only [cfamily_eq, creindex_eq, D_reindex, D_cpile]

variable [Finite J]

lemma cfamily_le_iff {a b : J → ComplexBand B t Unit} :
    cfamily a ≤ cfamily b ↔ ∀ j, a j ≤ b j := by
  simp only [cfamily_eq, creindex_eq, reindex_le_reindex, cpile_le_iff]

lemma cfamily_inf (a b : J → ComplexBand B t Unit) :
    cfamily (fun j => a j ⊓ b j) = cfamily a ⊓ cfamily b := by
  simp only [cfamily_eq, creindex_eq, cpile_inf, reindex_inf]

lemma cfamily_sup (a b : J → ComplexBand B t Unit) :
    cfamily (fun j => a j ⊔ b j) = cfamily a ⊔ cfamily b := by
  simp only [cfamily_eq, creindex_eq, cpile_sup, reindex_sup]

end

end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds
