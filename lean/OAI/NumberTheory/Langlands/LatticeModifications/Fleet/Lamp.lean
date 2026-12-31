module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Flood
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.Vocalist.Bulb
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Ruler
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.GridPave
import OAI.NumberTheory.Langlands.LatticeModifications.Sizes

/-!
# Lower shutter laws
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

open CategoryTheory.Langlands

open scoped Ac _root_.Topology
open ArchGrid Mesh Filter

variable [GenericKit.{0}] [VelocityKit.{0}] [ResidueKit.{0}] [BT.AptAPI.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {x : Chip}
  {I : Type} [Fintype I] [DecidableEq I]

section

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {q : Vocalist R p C} {m : Micro} {ℓ μ δ a B : ℝ}

theorem Flood.light [IsEmpty I] (h : f.Flood S x I m ℓ μ δ a B q)
    {ε} (he : 1 - ε ≤ (1 - δ)^2)
    (price : ∀ (t : TrimBits) (s : ℝ), |s| ≤ B →
      (1 - ε) * t.quota m s ≤ (1 - δ)^2 * t.lot m s) :
    f.Light S x m ℓ ε μ B q.vox := by
  have := h.valid.scalar
  have fp := factor_pos (f.gears S.chassis) x m h.pane.side.pos
  constructor
  · intro t ht T hp hc s hs H hH
    have hh := h.scanner _ hp (fun i => hc i none ((t.scanner m).mpr ht)) hs hH
    rw [mul_right_comm _ _ H] at hh
    have hr : q.vox.RankLaw := h.valid.vocal.rankLaw _ _
    apply le_trans _ (q.workers hr x h.air t ht T hc s hH hh)
    convert mul_le_mul_of_nonneg_right (price t s hs) (mul_nonneg fp.le hH.le) using 1 <;> ring
  · intro T hp hc s hs H hH
    apply le_trans _ (h.scanner T hp hc hs hH)
    gcongr

end

public theorem lamp [DeskAPI] (pan : PanoramaAPI)
    (rig : f.Rigorous) (feedback : f.Feedback) (arch : f.ArchLaw)
    (S : FieldSetup F) (hS : S.OkLie) (x : Chip)
    (I : Type) [Fintype I] [DecidableEq I] {ε} (hε : 0 < ε) :
    ∃ μ > 0, ∃ a ∈ Set.Ioo 0 μ, ∃ k > 0, ∀ {B}, 0 < B → ∀ᶠ m in comap Micro.M atTop,
      ∀ {ℓ}, Wide x m ℓ → f.ListOK S x m ℓ μ k ∧
        ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
          [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
          f.has D → f.Flash S x I m ℓ ε μ a B D ∧
            (IsEmpty I → f.Light S x m ℓ ε μ B D) := by
  obtain ⟨δ,hd,d1,ds⟩ : ∃ δ > 0, δ ≤ (1:ℝ) ∧ 1 - ε < (1 - δ)^2 := by
    exact ⟨min (ε/3) 1,by positivity,min_le_right ..,
      by nlinarith [min_le_left (ε/3) 1]⟩
  obtain ⟨μ,a,ha,hμ,pano⟩ := (pan I S.chassis.g δ hd).exists
  have hp := ha.trans hμ
  let g := f.gears S.chassis
  refine ⟨μ,hp,a,⟨ha,hμ⟩,_,kList_pos g hp,?_⟩
  intro B hB
  have pg : ∀ᶠ m in comap Micro.M atTop, ∀ ℓ, Wide x m ℓ →
      Pane I g x (S.chartAt x.style) S.chart m ℓ μ δ := by
    apply all_big
    intro _ _ _ hm
    exact uniformWide fun _ hl =>
      pane_eventually I g x _ _ hp hd hm hl
        (low_eventually _ _ hm hl (hS.coupled _) hp)
  have tp : Tendsto (fun m => (1-δ)^2 * (1-3/m.M)) (comap Micro.M atTop) (𝓝 ((1-δ)^2)) := by
    simpa only [sub_zero,mul_one] using
      ((tendsto_const_nhds (x := (3:ℝ))).div_atTop
        (tendsto_comap (f := Micro.M))).const_sub 1 |>.const_mul ((1-δ)^2)
  filter_upwards [pg,feedback S.chassis x,arch S hS x hB,DeskAPI.ready,pano B,lot_bound B,
    tp.eventually (lt_mem_nhds ds)] with m pg ha hr desk pano lot price
  intro ℓ hl
  have g' := pg ℓ hl
  refine ⟨⟨g'.low.mem,g'.size⟩,?_⟩
  intro _ _ _ _ _ _ _ _ _ h
  obtain ⟨q,v,rfl⟩ := rig.member h
  have h : f.Flood S x I m ℓ μ δ a B q :=
    ⟨g',d1,v.toValid,ha h,hr _ h hl,pano⟩
  refine ⟨h.flash desk ds.le,?_⟩
  intro hI
  refine h.light ds.le (fun t s hs => ?_)
  rw [← le_div_iff₀ (t.quota_pos ..), mul_div_assoc]
  exact price.le.trans (mul_le_mul_of_nonneg_left (lot t s hs) (sq_nonneg _))

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet
