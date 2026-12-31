module

public import OAI.NumberTheory.Langlands.RatAPI
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.Base.Sector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PicksNested
import OAI.NumberTheory.Langlands.WeightSum

/-!
# Sectors at designated places

A regular base groups its designated places along fields. An evaluation at
a rational place chooses a sector at each number field, compatibly as we
vary the field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-! ### Weight sums -/

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem sum_fiber_weight (v : Place K) (f : K →+* L)
    [Fintype {w : Place L // w.restrict f = v}] :
    ∑ w : {w : Place L // w.restrict f = v}, w.1.weight = v.weight := by
  exact (Finset.sum_subtype (v.over f) (fun w => Place.mem_over _ _ _) _).symm.trans (Place.sum_weight_over v f)

theorem bot_weight (v : Place (⊥ : LField)) : v.weight = 1 := by
  let f := algebraMap ℚ (⊥ : LField)
  rw [← Place.weight_rat (v.restrict f), ← Place.sum_weight_over _ f]
  have : (v.restrict f).over f = {v} := by
    ext
    rw [Place.mem_over, Finset.mem_singleton, injective_restrict_bot.eq_iff]
  rw [this, Finset.sum_singleton]

/-! ### Reindexing -/

namespace ArithmeticIntersections.Arith.Place

theorem Groups.bij {R : Arith} {u : R.Place} {I J : Type} {v : J → R.Place}
    (h : u.Groups v) {f : I → J} (hf : Function.Bijective f) :
    u.Groups (fun i => v (f i)) where
  finite := have := h.finite; Finite.of_injective f hf.injective
  under _ := h.under _
  coprime := fun _ _ e => h.coprime (hf.injective.ne e)
  sum_weight := by
    intro _
    have := h.finite
    let := Fintype.ofFinite J
    exact (Equiv.sum_comp (Equiv.ofBijective f hf) _).trans h.sum_weight

end ArithmeticIntersections.Arith.Place

/-! ### Grouping -/

namespace Base

open ArithmeticIntersections

variable (B : Base) [B.Regular] {F E : LField}

@[simp] theorem weight_rat_place (v : Place ℚ) : (B.rat v).weight = 1 :=
  (Regular.weight ..).trans (bot_weight _)

@[simp] theorem weight_prime (p : Nat.Primes) : (B.prime p).weight = 1 :=
  (Regular.weight ..).trans (bot_weight _)

theorem coprime_prime : Pairwise fun p q => (B.prime p).Coprime (B.prime q) :=
  fun _ _ h => Regular.coprime _ (fun e => h (botPrime_injective (Place.finite.inj e)))

theorem groups (h : F ≤ E) (v : Place F) :
    (B.place F v).Groups (fun w : {w : Place E // w.restrict (LField.incl h) = v} => B.place E w) where
  finite := inferInstance
  under w := by simpa only [w.2] using Regular.under (B := B) h w
  coprime := fun _ _ e => Regular.coprime E (Subtype.val_injective.ne e)
  sum_weight := by intro _; simp only [Regular.weight, sum_fiber_weight]

theorem groups_fin (h : F ≤ E) (v : FinPlace F) :
    (B.place F (.finite v)).Groups
      (fun w : {w : FinPlace E // w.restrict (LField.incl h) = v} => B.place E (.finite w)) :=
  (B.groups h (.finite v)).bij
    (f := fun w : {w : FinPlace E // w.restrict (LField.incl h) = v} =>
      ⟨.finite w, congrArg Place.finite w.2⟩)
    ⟨fun _ _ e => Subtype.ext (Place.finite.inj (congrArg Subtype.val e)), by
      rintro ⟨(w|w), hw⟩
      · exact ⟨⟨w,Place.finite.inj hw⟩,rfl⟩
      · cases hw⟩

theorem groups_rat (F : LField) (v : Place ℚ) :
    (B.rat v).Groups (fun w : {w : Place F // w.restrict (algebraMap ℚ F) = v} => B.place F w) := by
  unfold rat
  rw [show (fun w : Place F => w.restrict (algebraMap ℚ F) = v) =
    fun w => w.restrict (LField.incl bot_le) = botPlace v from by
      simp only [restrict_incl_bot, botPlace_injective.eq_iff]]
  exact B.groups (E := F) bot_le (botPlace v)

theorem groups_prime (F : LField) (p : Nat.Primes) :
    (B.prime p).Groups (fun w : {w : FinPlace F // w.p = p} => B.place F (.finite w)) := by
  unfold prime
  rw [show (fun w : FinPlace F => w.p = p) =
    fun w => w.restrict (LField.incl bot_le) = botPrime p from by
      simp only [fin_restrict_incl_bot, botPrime_injective.eq_iff]]
  exact B.groups_fin (E := F) bot_le (botPrime p)

theorem subsector (h : F ≤ E) (w : Place E) :
    (B.place E w).SectorOf (B.place F (w.restrict (LField.incl h))) :=
  (B.groups h _).sector ⟨w,rfl⟩

theorem subsector_rat {v : Place ℚ} {w : Place F}
    (h : w.restrict (algebraMap ℚ F) = v) : (B.place F w).SectorOf (B.rat v) :=
  (B.groups_rat F v).sector ⟨w,h⟩

theorem subsector_prime {p : Nat.Primes} {w : FinPlace F} (h : w.p = p) :
    (B.place F (.finite w)).SectorOf (B.prime p) :=
  (B.groups_prime F p).sector ⟨w,h⟩

theorem coprime_fin (F : LField) :
    Pairwise fun v w => (B.place F (.finite v)).Coprime (B.place F (.finite w)) :=
  fun _ _ h => Regular.coprime F (fun e => h (Place.finite.inj e))

/-! ### Picks -/

variable [B.R.Grouping] [B.R.GroupingEval]

open Arith.Place

theorem ratSector_eq_iff {v : Place ℚ} {e : (B.rat v).Eval} {w : Place F} :
    B.ratSector v e F = w ↔ e.Picks (B.place F w) :=
  epsilon_eq_iff_pick (B.groups_rat F) (Regular.coprime F) ..

theorem picks_ratSector (v : Place ℚ) (e : (B.rat v).Eval) (F : LField) :
    e.Picks (B.place F (B.ratSector v e F)) :=
  B.ratSector_eq_iff.mp rfl


@[simp] theorem restrict_ratSector_rat (v : Place ℚ) (e : (B.rat v).Eval) (F : LField) :
    (B.ratSector v e F).restrict (algebraMap ℚ F) = v :=
  fiber_of_pick (B.groups_rat F) (Regular.coprime F) (B.picks_ratSector ..)

theorem restrict_ratSector (v : Place ℚ) (e : (B.rat v).Eval) (h : F ≤ E) :
    (B.ratSector v e E).restrict (LField.incl h) = B.ratSector v e F := by
  set w := B.ratSector v e E
  have eqn : (w.restrict (LField.incl h)).restrict (algebraMap ℚ F) = v := by
    rw [← Place.restrict_comp, show (LField.incl h).comp (algebraMap ℚ F) = algebraMap ℚ E from Subsingleton.elim ..]
    exact B.restrict_ratSector_rat ..
  exact (B.ratSector_eq_iff.mpr
    ((B.subsector_rat eqn).picks_of_under (B.subsector h w).under (B.picks_ratSector ..))).symm

theorem prob_ratSector (v : Place ℚ) (w : Place F) (h : w.restrict (algebraMap ℚ F) = v) :
    (B.rat v).law.real {e | B.ratSector v e F = w} = w.weight := by
  simp only [B.ratSector_eq_iff, (B.subsector_rat h).eval.prob,
    Regular.weight, weight_rat_place, div_one]

theorem sector_eq_iff {p : Nat.Primes} {e : (B.prime p).Eval} {v : FinPlace F} :
    B.sector p e F = v ↔ e.Picks (B.place F (.finite v)) :=
  letI := inhabitedFinPlace F
  epsilon_eq_iff_pick (v := fun w => B.place F (.finite w))
    (B.groups_prime F) (B.coprime_fin F) ..

theorem picks_sector (p : Nat.Primes) (e : (B.prime p).Eval) (F : LField) :
    e.Picks (B.place F (.finite (B.sector p e F))) :=
  B.sector_eq_iff.mp rfl

@[simp] theorem p_sector (p : Nat.Primes) (e : (B.prime p).Eval) (F : LField) :
    (B.sector p e F).p = p :=
  fiber_of_pick (v := fun w => B.place F (.finite w))
    (B.groups_prime F) (B.coprime_fin F) (B.picks_sector ..)

theorem restrict_sector (p : Nat.Primes) (e : (B.prime p).Eval) (h : F ≤ E) :
    (B.sector p e E).restrict (LField.incl h) = B.sector p e F := by
  have eqn := (FinPlace.p_restrict (B.sector p e E) (LField.incl h)).trans (B.p_sector ..)
  exact (B.sector_eq_iff.mpr ((B.subsector_prime eqn).picks_of_under
    (B.subsector h (.finite _)).under (B.picks_sector ..))).symm

theorem ratSector_fin (v : FinPlace ℚ) (e : (B.rat (.finite v)).Eval) (F : LField) :
    B.ratSector (.finite v) e F = .finite (B.sector v.p e F) :=
  B.ratSector_eq_iff.mpr (B.picks_sector ..)

theorem prob_sector (p : Nat.Primes) (v : FinPlace F) (h : v.p = p) :
    (B.prime p).law.real {e | B.sector p e F = v} = (Place.finite v).weight := by
  simp only [B.sector_eq_iff, (B.subsector_prime h).eval.prob, Regular.weight, weight_prime, div_one]

theorem isLocallyConstant_ratSector (v : Place ℚ) (F : LField) :
    IsLocallyConstant fun e => B.ratSector v e F := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro e
  simp only [B.ratSector_eq_iff]
  exact (B.subsector_rat (B.restrict_ratSector_rat ..)).eval.clopen.isOpen.mem_nhds
    (B.picks_ratSector v e F)

theorem isLocallyConstant_sector (p : Nat.Primes) (F : LField) :
    IsLocallyConstant fun e => B.sector p e F := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro e
  simp only [B.sector_eq_iff]
  exact (B.subsector_prime (B.p_sector ..)).eval.clopen.isOpen.mem_nhds
    (B.picks_sector p e F)

end Base

end OAI.NumberTheory.Langlands
