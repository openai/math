module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool.Shift
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Veil
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose

/-! # A vacant shift -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool

open CategoryTheory.Langlands
open Filter Rates _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {I : Type} {o : Beacon B I} {l : S.Scope o.p}
  {U : UFrame I} {y : ℕ → S.QuakeShape}
  {r : Station I l y} {A : Badges}

variable (r A)

def blank (m : I → Micro) : Shift r A where
  take := ⟨∅,⊤⟩
  reserve := ⊤
  split := by constructor <;> simp
  m := m
  uniform := by simp [Take.Uniform]
  cam _ := ⟨_,aid _⟩

variable {r A} {m : I → Micro} {i : I}

private instance : IsEmpty ((blank r A m).stock i).Leaf :=
  ⟨fun l => Finset.notMem_empty _ l.1.prop⟩

variable (rank : ∀ i, (o.out i).vox.RankLaw)
include rank

local notation "B₀" => blank r A m

lemma blank_piece (x : r.poses A i) :
    rk ((B₀).piece i x) = ((B₀).stock i).target := by
  unfold Shift.piece Stock.coupon
  refine ((rank i).weave.weave ..).trans ?_
  simp [Stock.target]

lemma blank_paint
    {s : Bool} {J : Type} {z : A.slots} (P : J → SeedPatch ((r.v i).quake z) s)
    {w u a c δ loss} (hu : 0 < u) (hc : 0 < c) :
    r.Paint z P (m i) w u a c δ loss ((B₀).image i (u*c)) ((B₀).stock i).target := by
  intro ι _ _ x j G d _ _ t k hk _
  refine ⟨0,⟨le_rfl,hk.1⟩,?_⟩
  have e : (B₀).image i (u*c) ∘ x = fun t => genRed (u*c) ((B₀).piece i (x t)) := by
    funext t
    change ((win _).map (aid _)).push _ = _
    erw [AF.map_aid, Mor.aid_push]
  rw [e]
  have h := ((B₀).stock i).target_pos
  have fee : 0 < 2 * (m i).coldFee u := by unfold Micro.coldFee; positivity
  refine (Seed.pays_red _ (fun t => (blank_piece rank (x t)).ge) _).mono
    h.le le_rfl ?_ ?_ (mul_nonneg h.le (by unfold Micro.coldTol; positivity))
  · intro
    dsimp only
    split
    · simpa using fee.le
    · exact le_rfl
  · intro
    dsimp only
    split
    · simpa using fee.le
    · exact (mul_pos hu hc).le

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
