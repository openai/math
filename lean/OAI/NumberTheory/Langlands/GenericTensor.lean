module

public import OAI.NumberTheory.Langlands.FG.GenericLoc
public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.NumberTheory.Langlands.Serre.Data.FractionsTensor
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.FG.GenericExact
import OAI.NumberTheory.Langlands.FBTensorStrict
import OAI.CategoryTheory.Langlands.TailTensorExact
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.GenericBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Tensor descends to generic category

To check inversion, take ranks window by window; right-exactness
and product lengths give scaling in each evaluated length.
This yields rank scaling itself, and exactness after localization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
open MeasureTheory Filter

universe u

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

namespace FG

theorem len_tensor (A B : FB C) (e : Eval C) :
    genLen e (gen C (A ⊗ₒ B)) = genLen e (gen C A) * genLen e (gen C B) := by
  rw [genLen_gen, genLen_gen, genLen_gen]
  exact evlen_win_tensor e A (killed_win 1 B)

private theorem ae_scaled (A : FB C) {B D : FB C} (f : Mor B D) :
    ∀ᵐ e ∂evalLaw C,
      (genLen e).rk ((gen C).map (A ◁ₐ f)) =
        genLen e (gen C A) * (genLen e).rk ((gen C).map f) := by
  filter_upwards [ae_tendsto_genLen_rank f, ae_tendsto_genLen_rank (A ◁ₐ f)] with e he ke
  apply tendsto_nhds_unique ke
  refine (he.const_mul (genLen e (gen C A))).congr (fun d => ?_)
  change _ * _ = (evlen e).rk (win d A ◁ₐ (win d).map f) / d
  rw [genLen_gen, evrk_win_tensor e _ _ (killed_win d D), mul_div_assoc]

theorem scaled (A : FB C) {B D : FB C} (f : Mor B D) (e : Eval C) :
    (genLen e).rk ((gen C).map (A ◁ₐ f)) =
      genLen e (gen C A) * (genLen e).rk ((gen C).map f) :=
  congrFun (Measure.eq_of_ae_eq (ae_scaled A f) (continuous_genLen _)
    ((continuous_genLen _).mul (continuous_genLen _))) e

theorem monoidal (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] :
    (GenericSeed.data C).d.Monoidal Denom := by
  intro A B D s hs
  change ((gen C).map s).IsIso at hs
  change ((gen C).map _).IsIso
  rw [(len_faithful (FG C)).isIso_iff]
  constructor
  · unfold Length.rk Length.sb
    rw [← integral_genLen, ← integral_genLen]
    congr 1
    funext e
    change (genLen e).rk _ = _
    rw [scaled, (genLen e).rk_monic hs.monic, len_tensor]
  · unfold Length.rk Length.sb
    rw [← integral_genLen, ← integral_genLen]
    congr 1
    funext e
    change (genLen e).rk _ = _
    rw [scaled, (genLen e).rk_epic hs.epic, len_tensor]

instance : Tensor (FG C) := (loc C).tensor (monoidal C)

end FG

variable (C) in
@[instance_reducible] def genT : TFun (FB C) (FG C) :=
  (FG.loc C).tFun (FG.monoidal C)

theorem gen_tensor {A A' B B' : FB C} (f : Mor A A') (g : Mor B B') :
    (gen C).map (f ⊗ₐ g) = (gen C).map f ⊗ₐ (gen C).map g :=
  ((FG.loc C).tensor_map (FG.monoidal C) f g).symm

theorem genLen_tensor (e : Eval C) (X Y : FG C) :
    genLen e (X ⊗ₒ Y) = genLen e X * genLen e Y :=
  FG.len_tensor (FG.rep X) (FG.rep Y) e

theorem genLen_unit (e : Eval C) : genLen e (tUnit (FG C)) = 1 := by
  change genLen e (gen C (winUnit C)) = _
  rw [genLen_gen, TailTensor.evlen_unit]

theorem genLen_wl (e : Eval C) (X : FG C) {Y Z : FG C} (f : Mor Y Z) :
    (genLen e).rk (X ◁ₐ f) = genLen e X * (genLen e).rk f := by
  obtain ⟨_,s,g,h,k⟩ := gen_roof (A := FG.rep Y) (B := FG.rep Z) f
  have hk : (X ◁ₐ (gen C).map s).IsIso := (tLeft X).map_isIso h
  rw [← (genLen e).rk_epic_seq hk.epic, ← wl_seq, ← (genLen e).rk_epic_seq h.epic f, k]
  have w := FG.scaled (FG.rep X) g e
  rw [gen_tensor, AF.map_aid] at w
  exact w

instance : TensorExact (FG C) where
  tLeft_exact X := by
    apply FG.exact
    intro _ _ _ i p h
    have w := (h.tensor_left (FG.rep X)).gen
    rw [gen_tensor, gen_tensor, AF.map_aid] at w
    exact w
  tRight_exact X := by
    apply FG.exact
    intro _ _ _ i p h
    have w := (h.tensor_right (FG.rep X)).gen
    rw [gen_tensor, gen_tensor, AF.map_aid] at w
    exact w

end OAI.NumberTheory.Langlands
