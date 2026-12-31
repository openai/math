module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Lot.Ready.BladeSight
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.FuseCut

/-!
# Blade on a duet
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

lemma duet (hk : l.Kinematics) (law : l.FamilyLaw)
    (hl : L.Ready l a n) (hm : M.Ready l a n)
    (blade : Whet s D (L.Both M) ε) (hd : Screened s D d) :
    Duet d D l a L M n (ε * (L.dose * M.dose)) := by
  intro N N' g
  obtain ⟨k,kpos,hb,hb'⟩ :=
    ((eventually_gt_atTop 0).and ((hl.blade hk law).and (hm.blade hk law))).exists
  refine ⟨k,kpos,?_⟩
  intro target T δ _ H τ c c'
  obtain ⟨e,he⟩ := hd.fused (L.lab R) (M.lab R)
  obtain ⟨U,sub,reg,span⟩ :=
    glass_blade blade hd H (g.fuse e) (Fin N × Fin N') (L.bothParts M R)
  choose r hr hs using fun i => hb H U sub reg _ (c i)
  choose r' hr' hs' using fun i => hb' H U sub reg _ (c' i)
  obtain ⟨w,hw,cl⟩ := span
    (fun v i => sumRoutes _ _ (r i.1 v) (r' i.2 v))
    (fun A ha i => (hr i.1 A ha).sum (hr' i.2 A ha))
  refine ⟨w,hw,?_⟩
  intro z h τ' P Q seen seen'
  specialize cl z.val z.property (fun i => sumRoutes _ _ (L.song (P i.1)) (M.song (Q i.2)))
    (fun i => (hs i.1 z _ (seen _)).sum (hs' i.2 z _ (seen' _)))
  rw [L.both_cut M h e he P Q,Glass.fuse_cost,Lot.both_mass,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at cl
  exact cl

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
