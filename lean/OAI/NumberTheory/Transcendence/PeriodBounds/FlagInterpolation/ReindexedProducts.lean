module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.CoordinateFormula
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Naturality
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.GraphFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Reindexing

/-!
# Products and reindexing

Also compare LocalEstimates.BlockMatrices.Reading.Needle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

variable {Ω I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open FullBand

section
variable {u : Ultrafilter Ω} {K : LogScale u}
    {g : Matrix I I (UltraGerm u ℂ)} {h : Matrix J J (UltraGerm u ℂ)}

-- Compare ThermalShift.Feasible.pair
lemma diag_inv (ug : IsUnit g) (uh : IsUnit h) :
    (fromBlocks g 0 0 h)⁻¹ = fromBlocks g⁻¹ 0 0 h⁻¹ := by
  rw [inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true ug uh)]
  simp

lemma Clear.pair (a : Clear K g) (b : Clear K h) :
    Clear K (fromBlocks g 0 0 h) where
  unit := isUnit_fromBlocks_zero₂₁.mpr ⟨a.unit,b.unit⟩
  small := all_blocks a.small .zero .zero b.small
  rev := by
    rw [diag_inv a.unit b.unit]
    exact all_blocks a.rev .zero .zero b.rev

end

lemma Clear.reindex {u : Ultrafilter Ω} {K : LogScale u} {g : Matrix I I (UltraGerm u ℂ)}
    (a : Clear K g) (e : I ≃ J) :
    Clear K (Matrix.reindex e e g) where
  unit := a.unit.map (Matrix.reindexAlgEquiv (UltraGerm u ℂ) (UltraGerm u ℂ) e)
  small _ _ := a.small _ _
  rev := by rw [inv_reindex]; exact fun _ _ => a.rev _ _

namespace Station
variable [Digit] [Stove] {B : Batch Ω} [B.VanishingBatch] {t : Therm} {S : Station B t}
  {P : PairGauge} {σ : ℕ → ℝ} {ξ : Splits}

namespace Ready
variable (h : S.Ready P σ)
include h

lemma face_pair (s) {F : Tape _ I} {G : Tape _ J}
    (hf : Fits S.N F) (hg : Fits S.N G) :
    S.face s (pairTape F G) = (S.face s F).ctensor (S.face s G) := by
  obtain ⟨_,_,a,c⟩ := hf.clear S.K
  obtain ⟨_,_,b,q⟩ := hg.clear S.K
  rw [h.read s (hf.pair hg) (a.pair b) (c.pair q), h.read s hf a c, h.read s hg b q,
      ← jack_ctensor a.unit b.unit, rim, cfamily_sum]
  rfl

lemma face_reindex (s) {F : Tape _ I} {G : Tape _ J} {e : I ≃ J}
    (hf : Fits S.N F) (p : ReindexesFlags e F G) :
    (S.face s F).creindex e = S.face s G := by
  obtain ⟨_,_,a,c⟩ := hf.clear S.K
  rw [h.read s hf a c, h.read s (p.fits hf) (p.shows a) (c.reindex e),
    ← jack_creindex a.unit, rim, creindex_cfamily]
  rfl

end Ready

variable [StateSpace.DialLaw]

section
omit [DecidableEq I] [DecidableEq J]

lemma slot_many (S : Station B t) (ξ) (r) :
    S.slot I ξ r = cfamily fun _ => S.slot Unit ξ r := by
  fin_cases r
  · exact S.bulb_many ξ.s
  · change _ ⊓ _ = cfamily fun _ => _ ⊓ _
    rw [cfamily_inf, ← bulb_many, ← veil_many]
  · exact S.veil_many ξ.a

lemma slot_pair (S : Station B t) (ξ) (r) :
    S.slot (I ⊕ J) ξ r = (S.slot I ξ r).ctensor (S.slot J ξ r) := by
  rw [slot_many, cfamily_sum, ← slot_many, ← slot_many]

lemma slot_reindex (S : Station B t) (ξ) (e : I ≃ J) (r) :
    (S.slot I ξ r).creindex e = S.slot J ξ r := by
  rw [slot_many, creindex_cfamily, ← slot_many]

omit [StateSpace.DialLaw] in
lemma creindex_inf (e : I ≃ J) (x y : ComplexBand B t I) :
    (x ⊓ y).creindex e = x.creindex e ⊓ y.creindex e := by
  rw [creindex_eq, creindex_eq, creindex_eq, reindex_inf]

omit [StateSpace.DialLaw] in
lemma creindex_sup (e : I ≃ J) (x y : ComplexBand B t I) :
    (x ⊔ y).creindex e = x.creindex e ⊔ y.creindex e := by
  rw [creindex_eq, creindex_eq, creindex_eq, reindex_sup]
end

namespace Ready
variable (h : S.Ready P σ)
include h

lemma flame_reindex {e : I ≃ J} {F : Fin 3 → Tape _ I} {G : Fin 3 → Tape _ J}
    (hf : ∀ i, Fits S.N (F i)) (p : ∀ i, ReindexesFlags e (F i) (G i)) :
    (S.flame ξ F).creindex e = S.flame ξ G := by
  simp only [flame, flash, combine, creindex_sup, creindex_inf, ← conj_creindex, slot_reindex,
    h.face_reindex _ (hf _) (p _)]

lemma flame_pair {F : Fin 3 → Tape _ I} {G : Fin 3 → Tape _ J}
    (hf : ∀ i, Fits S.N (F i)) (hg : ∀ i, Fits S.N (G i)) :
    S.flame ξ (fun i => pairTape (F i) (G i)) = (S.flame ξ F).ctensor (S.flame ξ G) := by
  simp only [flame, flash, combine, slot_pair, h.face_pair _ (hf _) (hg _),
    ← ctensor_inf, ← ctensor_sup, conj_ctensor]

lemma state_pair {X : Pack B.U I} {Y : Pack B.U J}
    (hx : X.Valid S.N) (hy : Y.Valid S.N) :
    (S.assignedFlags ξ).state (X.pair Y) =
      ((S.assignedFlags ξ).state X).ctensor ((S.assignedFlags ξ).state Y) := by
  have e : S.spun (X.pair Y) = fun i => pairTape (S.spun X i) (S.spun Y i) := by
    funext i
    simp only [spun, Pack.pair, tilt_sum]
    rw [diag_inv (tilt_unit ..) (tilt_unit ..), push_pair]
  rw [state_eq, state_eq, state_eq, e, h.flame_pair (spun_fits hx) (spun_fits hy),
    ← jack_ctensor (tilt_unit ..) (tilt_unit ..)]
  simp only [Pack.pair, tilt_sum]

lemma natural : (S.assignedFlags ξ).Natural S.N := by
  classical
  intro i j _ _ e X Y hx hw p
  let := Fintype.ofFinite i
  let := Fintype.ofFinite j
  change ∀ r, ReindexesFlags e (X.flag r) (Y.flag r) at p
  have u : tilt S.K Y.wt = Matrix.reindex e e (tilt S.K X.wt) := by
    rw [hw, tilt_diag, tilt_diag, reindex_apply, submatrix_diagonal_equiv]
    rfl
  have v (r) : ReindexesFlags e (S.spun X r) (S.spun Y r) := by
    rw [spun, spun, u, inv_reindex]
    exact (p r).push _
  exact ⟨fun r => (p r).fits (hx r), by
    rw [state_eq, state_eq, u, ← jack_creindex (tilt_unit ..),
      h.flame_reindex (spun_fits hx) v]⟩

end Ready
end Station
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
