module

public import OAI.NumberTheory.Langlands.RS.EisensteinAPI
public import OAI.NumberTheory.Langlands.RS.Eis.Periods
public import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.MGL.BinaryTop
import OAI.NumberTheory.Langlands.MGL.BinaryMap
import OAI.NumberTheory.Langlands.RS.Plucker
import OAI.NumberTheory.Langlands.FastGL

/-!
# Intersection of lower parabolic with upper N

For unfolding, through rational and adelic points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open _root_.MeasureTheory Filter Topology MGL

namespace Eis

open MeasureTheory.Langlands

open scoped FastGL

variable {a b n : ℕ} (h : a+b=n)
local notation "s" => Blocks.bin a b h
local notation "P" => Blocks.lower s

abbrev PairN (a b : ℕ) (R : Type) [CommRing R] := unip a R × unip b R

section
variable {R : Type} [CommRing R]

def levi : PairN a b R →* unip n R where
  toFun x := ⟨block₂ a b h (x.1.val, x.2.val), (block₂_mem_unip ..).mpr ⟨x.1.prop,x.2.prop⟩⟩
  map_one' := Subtype.ext (map_one (block₂ ..))
  map_mul' x y := Subtype.ext (map_mul (block₂ ..) (x.1.val,x.2.val) (y.1.val,y.2.val))

lemma levi_mem (x : PairN a b R) : (levi h x).val ∈ P R := block₂_mem_lower ..

lemma levi_injective : Function.Injective (levi h (R := R)) := by
  intro x y e
  have f := block₂_injective h (congrArg Subtype.val e)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst f)) (Subtype.ext (congrArg Prod.snd f))

lemma levi_iff (u : unip n R) : u ∈ (levi h).range ↔ u.val ∈ P R := by
  refine ⟨?_, fun hu => ?_⟩
  · rintro ⟨x,rfl⟩
    exact levi_mem h x
  let p : (s).parabolic R := ⟨u.val, (s).borel_le_parabolic (unip_le_borel u.prop)⟩
  let d := proj₂ a b h p
  have eq : block₂ a b h d = u.val := by
    apply Units.ext
    apply (s).ext_slice
    rintro (_|_) (_|_)
    · rw [slice_block₂_ul]; rfl
    · rw [slice_block₂_ur]
      exact (Matrix.ext ((lower_iff_entries s _).mp hu)).symm
    · rw [slice_block₂_ll]
      exact ((s).mem_parabolic_iff_slice.mp p.prop _ _ (by decide)).symm
    · rw [slice_block₂_lr]; rfl
  have du : block₂ a b h d ∈ unip n R := eq.symm ▸ u.prop
  obtain ⟨l,r⟩ := (block₂_mem_unip ..).mp du
  exact ⟨(⟨_,l⟩,⟨_,r⟩), Subtype.ext eq⟩

lemma levi_closed [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    IsClosedEmbedding (levi h (R := R)) := by
  refine (isClosed_unip.isClosedEmbedding_subtypeVal).of_comp_iff.mp ?_
  exact (isClosedEmbedding_block₂ _).comp
    (isClosed_unip.isClosedEmbedding_subtypeVal.prodMap
      isClosed_unip.isClosedEmbedding_subtypeVal)

end

variable {F : Type} [Field F] [NumberField F]
local notation "N" => unip n (Adele F)
local notation "U" => unip n F
local notation "G" => MGL n (Adele F)
local notation "D" => PairN a b (Adele F)

variable (a b F) in
abbrev drat := (unr a F).prodMap (unr b F)

lemma square : (levi h).comp (drat a b F) = (unr n F).comp (levi h) := by
  apply MonoidHom.ext
  intro x
  exact Subtype.ext (map_block₂ (algebraMap F (Adele F)) h (x.1.val,x.2.val)).symm

lemma whit_levi (ψ : AddCharacter (Adele F)) (u : D) :
    ψ.whit (levi h u) = ψ.whit u.1 * ψ.whit u.2 := by
  simp [AddCharacter.whit_apply, levi, simpleSum_block₂]

variable (a b F) in
abbrev dlevi : Measure D := (dn a F).prod (dn b F)

variable (a b F) in
abbrev dperiod : Measure D := (unipDHaar a F).prod (unipDHaar b F)

variable (F) in
abbrev outer : Measure N := qHaar (levi h) (dlevi a b F) (dn n F)

lemma levi_period [HaveUnipotentDHaar F] :
    Period (drat a b F) (dlevi a b F) (dperiod a b F) :=
  (period _ _).prod (period _ _)

lemma haar_outer : IsQHaar (levi h) (dlevi a b F) (dn n F) (outer h F) :=
  isQHaar_qHaar (levi_closed h) _ _

end Eis

end OAI.NumberTheory.Langlands.RS
