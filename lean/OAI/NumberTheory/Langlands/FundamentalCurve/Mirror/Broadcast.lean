module
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots.RootSheet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tile.Flash
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Booster

/-! Broadcasting sector pulses on roots. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open CategoryTheory.Langlands

open ED Torsion
open Code
open scoped Ac Space

set_option autoImplicit false

open AlignCal Var

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C}

variable [TensorExact C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open _root_.Topology
variable {W : Bank N}


variable {σ : Type} [Fintype σ] {w : Ctx Noise}
variable {X : σ → C} {r : Roots S w X}


section
omit [Space N] [Space C] [SpaceTensor C] [Wired S]
omit [Phases] [Division] [TorsionData] [UnaryLaws]

open AlignCal.Mount

lemma root_exit (h : r.sheet.Valid)
    {f : ∀ i, Mor (X i) (X i)} {u : ∀ i, Mor (r.tail i) (r.tail i)}
    (hf : ∀ i, Fits (office S w) (r.enter i) (r.enter i) (f i) (u i)) (i : σ) :
    h.exit i ≫ₐ bipro.map f = (r.sheet.stripe i).map (u i) ≫ₐ h.exit i := by
  have hg : bipro.map f ≫ₐ r.sheet.inc =
      r.sheet.inc ≫ₐ S.move w (bipro.map u) := Fits.map hf
  apply h.monic.cancel.mp
  erw [Mor.seq_assoc,hg,← Mor.seq_assoc,h.exit_inc,Mor.seq_assoc,h.exit_inc]
  erw [Sheet.hem,Stage.move]
  change _ = (aid _ ⊗ₐ S.amp.map (u i)) ≫ₐ _
  erw [tMap_seq_tMap,tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq,← AF.map_seq,← AF.map_seq,
    bipro.incl_map]
  rfl
end


lemma Mantle.broadcast {L : Type} [AddCommGroup L]
    (a : Mantle L r.sheet) {x : L} {d : ℤ}
    {f : P → ∀ i, Mor (X i) (X i)} {u : ∀ i, P → Mor (r.tail i) (r.tail i)}
    (hf : ∀ t i, AlignCal.Mount.Fits (office S w) (r.enter i) (r.enter i) (f t i) (u i t))
    (he : ∀ i : σ, (a.tile i).emits x d 0 (u i)) :
    (a.room.curve x d 0).has (fun t => bipro.map (f t)) := by
  intro y
  rw [a.room.mem_curve]
  intro i
  have e (t) : bipro.map (f t) ≫ₐ a.room.split.proj i =
      a.room.split.proj i ≫ₐ (r.sheet.stripe i).map (u i t) := by
    apply a.room.split.ext_out
    intro j
    have k : a.room.split.incl j ≫ₐ _ =
        (r.sheet.stripe j).map (u j t) ≫ₐ a.room.split.incl j :=
      root_exit a.valid (hf t) j
    erw [←Mor.seq_assoc,k,Mor.seq_assoc,←Mor.seq_assoc (a.room.split.incl j) (a.room.split.proj i)]
    obtain rfl|h := eq_or_ne j i
    · erw [a.room.split.diag,Mor.seq_aid,Mor.aid_seq]; rfl
    · erw [a.room.split.off h,Mor.seq_zero,Mor.zero_seq]
  simp only [←Mor.seq_apply,e]
  erw [show (fun s => (a.room.split.proj i ≫ₐ (r.sheet.stripe i).map (u i s)) y) =
    (fun s => (r.sheet.stripe i).map (u i s) (a.room.split.proj i y)) from
      funext (fun s => Mor.seq_apply ..)]
  exact ((he i).map _ (r.sheet.linear i)).has (a.room.split.proj i y)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
