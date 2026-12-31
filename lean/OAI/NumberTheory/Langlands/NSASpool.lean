module

public import OAI.NumberTheory.Langlands.PiCat
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Bounded sequence tensor category

Like SeqCat, but without abelianness. Arrows are simply arbitrary sequences,
without quotienting. The mass function serves to specify which objects to keep.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac Topology

/-- A mass for forming bounded sequence tensor categories. -/
structure SpoolData (N : Ac) [Tensor N] where
  mass : N → ℝ
  nonneg (X) : 0 ≤ mass X
  zero : mass 0 = 0
  add (X Y) : mass (bip X Y) = mass X + mass Y
  one : mass (tUnit N) = 1
  mul (X Y) : mass (X ⊗ₒ Y) = mass X * mass Y

namespace UFrame

open CategoryTheory.Langlands

variable {I : Type*} (U : UFrame I) {N : I → Ac} [∀ i, Tensor (N i)]
  (S : ∀ i, SpoolData (N i))

@[instance_reducible]
def spoolSub' : FullSub (Ac.pi N) where
  mem X := ∃ c, ∀ᶠ i in U.f, (S i).mass (X i) ≤ c
  zero := ⟨0, Eventually.of_forall fun i => (S i).zero.le⟩
  add := by
    rintro X Y ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c+d, (hc.and hd).mono fun i h => ((S i).add ..).le.trans (add_le_add h.1 h.2)⟩

abbrev spool : Ac := (U.spoolSub' S).cat

instance : (U.spoolSub' S).UnitClosed := ⟨⟨1, Eventually.of_forall fun i => (S i).one.le⟩⟩

instance : (U.spoolSub' S).MulClosed where
  mul := by
    rintro X Y ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c*d, (hc.and hd).mono fun i h => ?_⟩
    exact ((S i).mul ..).le.trans
      (mul_le_mul h.1 h.2 ((S i).nonneg _) (((S i).nonneg _).trans h.1))

/-- Strict tensor functor taking the i-th coordinate. -/
@[instance_reducible]
def spoolEval (i : I) : TFun (U.spool S) (N i) where
  toAF := (U.spoolSub' S).incl.seq (Ac.eval N i)
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

def spoolMor (X Y : U.spool S) (f : ∀ i, Mor (X.1 i) (Y.1 i)) : Mor X Y :=
  Ac.piMor (X := X.1) (Y := Y.1) f

theorem spool_ext {X Y : U.spool S} {f g : Mor X Y}
    (h : ∀ i, (U.spoolEval S i).map f = (U.spoolEval S i).map g) : f = g :=
  Mor.pi_ext (X := X.1) (Y := Y.1) h

/-! Limit mass -/

theorem tendsto_spool (X : U.spool S) :
    Tendsto (fun i => (S i).mass (X.1 i)) U.f (𝓝 (limUnder U.f (fun i => (S i).mass (X.1 i)))) := by
  obtain ⟨c, hc⟩ := X.2
  let f i := (S i).mass (X.1 i)
  have h : ∀ᶠ i in U.f, f i ∈ Set.Icc 0 c := hc.mono fun i h => ⟨(S i).nonneg _, h⟩
  obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds (U.ultra.map f)
    (le_principal_iff.mpr h)
  change Tendsto f U.f (𝓝 l) at hl
  exact hl.limUnder_eq.symm ▸ hl

def spoolMass : SpoolData (U.spool S) where
  mass X := limUnder U.f (fun i => (S i).mass (X.1 i))
  nonneg X := ge_of_tendsto (U.tendsto_spool S X) (Eventually.of_forall fun i => (S i).nonneg _)
  zero := (tendsto_const_nhds.congr (fun i => (S i).zero.symm)).limUnder_eq
  one := (tendsto_const_nhds.congr (fun i => (S i).one.symm)).limUnder_eq
  add X Y := (((U.tendsto_spool S X).add (U.tendsto_spool S Y)).congr
    (fun i => ((S i).add ..).symm)).limUnder_eq
  mul X Y := (((U.tendsto_spool S X).mul (U.tendsto_spool S Y)).congr
    (fun i => ((S i).mul ..).symm)).limUnder_eq

theorem tendsto_spoolMass (X : U.spool S) :
    Tendsto (fun i => (S i).mass (X.1 i)) U.f (𝓝 ((U.spoolMass S).mass X)) :=
  U.tendsto_spool S X

end UFrame
end OAI.NumberTheory.Langlands
