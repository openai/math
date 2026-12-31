module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Warming
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SailWide
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePaint
import OAI.NumberTheory.Langlands.LatticeModifications.UpperRates
import OAI.NumberTheory.Langlands.LatticeModifications.WindowOutput

/-!
# Warming and ordinary reimbursement
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

open CategoryTheory.Langlands

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {H : Fleet R p}

private lemma rankLaw (rig : H.Rigorous)
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]
    {D : Vox R p C} (m : H.has D) : D.RankLaw := by
  obtain ⟨_,g,rfl⟩ := rig.member m
  let := g.scalar
  exact g.vocal.rankLaw ..

variable [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {l : S.Scope p} {fit : l.Quake → Prop}

lemma warming (rig : H.Rigorous) (shelf : H.ShelfLaw l fit) : H.Warming fit := by
  intro y I C _ _ _ _ _ _ _ _ _ U D f T t z A climate fits valid member ne r c
  have : U.CI := (valid.flight.big _ ne.choose_spec).ci
  have rv : r.Valid U A := climate.valid valid
  have hv : c.Valid U := rv.capsule_valid (fun i => rankLaw rig (member i)) ..
  let v := Viewport.one U
  have sh := shelf r D (v := v) member rv (fun _ j => fits _ (valid.slots j))
    (r.live_top U A) (fun _ => rfl) hv
  apply Capsule.windowLower hv v (D := r.Home U A) (fun _ => rfl)
    (fun _ _ h _ _ q => q.mono h) (fun _ x => x)
  rw [← t.wage, ← one_mul (t.sched.wage ..)]
  exact (sh.height zero_le_one).ge

lemma lunch (rig : H.Rigorous) (warm : H.Warming fit) (sail : H.SailWide l fit) :
    H.Lunch fit := by
  intro y I C _ _ _ _ _ _ _ _ _ U D f T t z A climate fits valid member ne r c
  have : U.CI := (valid.flight.big _ ne.choose_spec).ci
  have rv : r.Valid U A := climate.valid valid
  have hv : c.Valid U := rv.capsule_valid (fun i => rankLaw rig (member i)) ..
  refine ⟨hv, fun k hk => Filter.Eventually.of_forall fun i x => ?_, fun un => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (le_mul_of_one_le_left (c.mass_pos i).le hk.le)
    exact (r.cut_le ⊤ A i (rankLaw rig (member i)) x).trans <|
      (r.lot_le ..).trans_eq (r.quota_eq ..)
  · rw [← t.wage]
    exact Capsule.upper_of_cofinal hv (sail r D member rv
      (fun _ j => fits _ (valid.slots j)) un hv)
  · exact (warm climate fits valid member ne).lower fun _ _ _ q => q.1

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet
