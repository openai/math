module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Screen

/-!
# Blade with glass background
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

variable {ι : Type} [Fintype ι] {J : ι → LeafJob S.chassis} {ε : ℝ}

def Whet (s : Screen R p) (D : Vox R p C)
    (J : ι → LeafJob S.chassis) (ε : ℝ) : Prop :=
  ∀ {R V H Z b}, s.admits D R V H Z b → BladeAt D J ε R V H Z b

lemma glass_blade (blade : Whet s D J ε) (hd : Screened s D d)
    {target t δ k} (H : Chamber (Cyc.base p 0) target t δ k)
    {L : Lab K} (g : Glass d (D.wire L)) (σ : Type) [Fintype σ]
    (P : Lab.Parts L (fun i => (J i).lab R)) :
    ∃ S : Study (Cyc.K p), H.openSet ⊆ S.region ∧ S.RegOn H.openSet id ∧
      ∀ z : Cyc.K p → σ → Routes J p,
        (∀ A ≥ 0, ∀ i, BladeOn J S H.openSet A (fun v => z v i)) →
      ∃ w, WPSHOn H.openSet w ∧
        ∀ v, pt v ∈ H.openSet →
          let h := H.width (pt v)
          ∀ y : σ → Routes J p, (∀ i, BladeSight J h (z v i) (y i)) →
            |w v - g.cost v h (Finset.univ.sup (fun i => genRed h (strum D J P (y i))))| ≤
              h * (Fintype.card σ * (ε * ∏ i, (J i).mass) * g.amp) := by
  obtain ⟨U,ad,sub,reg,ok⟩ := hd.study H
  obtain ⟨_,pos,A,bd⟩ := H.bounded
  obtain ⟨lo,hi⟩ := bd _ (H.covers H.mem)
  have hA : 0 < A := pos.trans (lo.trans hi)
  refine ⟨U,sub,reg,fun z hz => ?_⟩
  obtain ⟨w,hw,cl⟩ := blade (ok _ _ g.admitted) ad H.isOpen sub H.harm A hA
    (fun v hv => ⟨pos.trans (bd _ hv).1,(bd _ hv).2.le⟩) L P σ g.Q g.f g.a z (hz _ hA.le)
  refine ⟨w,hw,?_⟩
  intro v hv h y hy
  unfold Glass.cost Glass.bg
  rw [sup_comm (genRed h g.a)]
  refine (cl v hv y hy).trans ?_
  unfold Glass.amp
  rw [len_gen]
  dsimp [h]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
