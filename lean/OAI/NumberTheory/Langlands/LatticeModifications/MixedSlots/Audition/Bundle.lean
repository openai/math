module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Capsule
public import OAI.NumberTheory.Langlands.Lot
import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-!
# Substacks, rank bound for capsules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {a : Trial w} {f : Fleet R p}

namespace Audition

variable (x : Audition a f) (s : Finset w.B)

/-- Substack. Still indexed by all poses, to facilitate induction on substacks. -/
def band : Capsule x.C a.Pose where
  bundle i := (x.vox i).wire (stack (a.partLab R i) s)
  cut i y := (x.vox i).weave.tuck (a.partCut (x.vox i) i y) _
  mass i :=
    ∏ b ∈ s, ((a.r b).mass (w.badges b) i * ((a.r b).s i).weight (w.badges b))
  unit i :=
    ∏ b ∈ s, (a.r b).unit (f.gears ((w.key b).setup S).chassis) (w.badges b) i
  mass_pos _ := Finset.prod_pos fun b _ =>
    mul_pos ((a.r b).mass_pos ..) (Schedule.weight_pos ..)
  unit_pos _ := Finset.prod_pos fun b _ => (a.r b).unit_pos ..

lemma full : x.band .univ = x.capsule := rfl

lemma band_mass (i) : (x.band s).mass i = ∏ b ∈ s, (x.block b).mass i := by
  simp only [band, block, Station.capsule, Reserve.top_mass]

lemma band_unit (i) : (x.band s).unit i = ∏ b ∈ s, (x.block b).unit i := by
  simp only [band, block, Station.capsule, Reserve.top_unit]

abbrev Tuneful : Prop := ∀ i, (x.vox i).RankLaw

variable {x}

lemma block_valid (h : x.Tuneful) (b) : (x.block b).Valid a.U :=
  (a.valid_r b).capsule_valid h _ _

lemma rk_band (h : x.Tuneful) (i y) :
    rk ((x.band s).cut i y) = ∏ b ∈ s, rk ((x.block b).cut i (y b)) := by
  unfold band Weaver.tuck
  refine ((h i).weave.weave _ _).trans ?_
  exact Finset.prod_attach _ (fun b => rk ((x.block b).cut i (y b)))

lemma band_cut_le (h : x.Tuneful) (i y) :
    rk ((x.band s).cut i y) ≤ (x.band s).mass i := by
  rw [rk_band s h, band_mass]
  exact Finset.prod_le_prod₀ (fun _ _ => rk_nonneg _) fun b _ =>
    ((a.r b).cut_le _ _ _ (h i) _).trans <|
      ((a.r b).lot_le ..).trans_eq ((a.r b).quota_eq ..)

lemma band_valid (h : x.Tuneful) : (x.band s).Valid a.U where
  mass_le := by
    choose k hk using fun b => (block_valid h b).mass_le
    refine ⟨∏ b ∈ s, k b, (eventually_all.mpr hk).mono fun i hi => ?_⟩
    rw [band_mass, band_unit, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun b _ => ((x.block b).mass_pos i).le) fun b _ => hi b
  cut_le := ⟨1, Eventually.of_forall fun i y => by rw [one_mul]; exact band_cut_le s h i y⟩

lemma Tuneful.cut_le (h : x.Tuneful) (i y) :
    rk (x.capsule.cut i y) ≤ x.capsule.mass i :=
  band_cut_le .univ h i y

lemma Tuneful.valid (h : x.Tuneful) : x.capsule.Valid a.U :=
  band_valid .univ h

lemma Tuneful.efficient (h : x.Tuneful) : x.capsule.Efficient a.U :=
  fun _ hk => Eventually.of_forall fun i y =>
    (h.cut_le i y).trans (le_mul_of_one_le_left (x.capsule.mass_pos i).le hk.le)

end Audition
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
