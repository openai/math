module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Lot.Ready.BladeSight
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Lot.RollCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.GlassBlade

/-!
# Blade on a solo
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open FieldSetup Rates
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]

variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

open BLine Cyc Filter

variable {s : Screen R p} {D : Vox R p C} {d : Diary p C}

variable [Fr.API p] [Digit.ShellAPI] {L M : Lot S} {n : ℕ} {ε : ℝ}

lemma solo (hk : l.Kinematics) (law : l.FamilyLaw)
    (hl : L.Ready l a n) (blade : Whet s D L.Jobs ε) (hd : Screened s D d) :
    Solo d D l a L n (ε * L.dose) := by
  intro g
  obtain ⟨k,kpos,hb⟩ := ((eventually_gt_atTop 0).and (hl.blade hk law)).exists
  refine ⟨k,kpos,?_⟩
  intro target T δ _ H τ c
  obtain ⟨U,sub,reg,span⟩ := glass_blade blade hd H g Unit (L.staves R)
  obtain ⟨r,hr,hs⟩ := hb H U sub reg _ c
  obtain ⟨w,hw,cl⟩ := span (fun v _ => r v) (fun A ha _ => hr A ha)
  refine ⟨w,hw,?_⟩
  intro z h τ' P seen
  simpa only [Fintype.card_unit, Nat.cast_one, one_mul, Lot.prod_mass,
    Lot.strum_cut, Finset.sup_const Finset.univ_nonempty] using
    cl z.val z.property (fun _ => L.song P) (fun _ => hs z P seen)

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
