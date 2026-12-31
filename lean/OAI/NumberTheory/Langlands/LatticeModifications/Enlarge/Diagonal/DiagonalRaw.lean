module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension.Raw
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Relay

/-!
# Arrow dictionary for enlargement by a step

The support criterion on a diagonal bank uses Step lifts.
Whiskering of enlarged arrows uses the Mount dictionary and
then Step whiskering; pulling back (for the rank lamp)
preserves computation on families due to agreement for
constant-family arrows, applied at the tensor constraints.
See `DiagonalYear`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal
open scoped Ac

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {M : Ac} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
  {S : Store} {W : Stock M S} [W.Sound] {h : W.F.Scales 1}
  (R : Stock.Step U (fun _ => W) (fun _ => h))

local notation "Δ" => U.rankedDiagT M
local notation "Q" => U.ranked (fun _ => W.C)
local notation "V" => Extension.V (enlarge R)

section
variable {X Y Z : M}

/-- Use a family to represent an enlarged arrow. -/
abbrev entry (f : I → W.arr X Y) : (V).arr X Y := (Q).map ((V).F X) ((V).F Y) f

theorem entry_seq (f : I → W.arr X Y) (g : I → W.arr Y Z) :
    entry R (fun i => f i ≫ₐ g i) = entry R f ≫ₐ entry R g :=
  (Q).map_seq ((V).F X) ((V).F Y) ((V).F Z) f g

theorem entry_promotion (f : W.arr X Y) :
    (enlarge R).push.map f = entry R (fun _ => f) := rfl

theorem entry_passive (f : Mor X Y) :
    (V).F.map f = entry R (fun _ => W.F.map f) := rfl

theorem wr (f : (V).arr X Y) (Z : M) :
    (V).A.wr f Z = R.stock.A.wr (show R.stock.arr (Δ X) (Δ Y) from f) (Δ Z) := by
  have h := (mount R).read_wr f Z
  rw [read, read, U.rankedDiagT_mul, U.rankedDiagT_mul, IsoA.refl_hom,
    IsoA.refl_hom, R.stock.F.map_aid, R.stock.F.map_aid, Mor.aid_seq, Mor.seq_aid] at h
  change (mount R).adjusted.A.wr f Z = _
  rw [Expand.Hoist.adjusted_active]
  exact h.symm

theorem entry_wr (f : I → W.arr X Y) (Z : M) :
    (V).A.wr (entry R f) Z = entry R (fun i => W.A.wr (f i) Z) := by
  rw [wr]
  exact R.wr_map (Δ X) (Δ Y) (Δ Z) f

theorem entry_wl (Z : M) (f : I → W.arr X Y) :
    (V).A.wl Z (entry R f) = entry R (fun i => W.A.wl Z (f i)) := by
  unfold Active.wl
  rw [entry_wr, entry_passive, entry_passive, ← entry_seq, ← entry_seq]

theorem entry_supported (r : S.Region) (f : I → W.arr X Y)
    (hf : ∀ᶠ i in U.f, W.stored.Supports r (f i)) :
    (V).stored.Supports ((enlarge R).seed r) (entry R f) := by
  rw [supports_iff, seed]
  exact R.supports_map _ (Δ X) (Δ Y) f hf
end

variable {N : Ac} [Tensor N] [QLinear N] (t : TFun N M)
  [(W.pull t).Sound] (p : (W.pull t).Prepared) {X Y : N}

local notation "b" => Extension.rankBoost (enlarge R) t p
local notation "Wt" => W.pull t

theorem boost_wr (f : I → (Wt).arr X Y) (Z : N) :
    (b).active.wr (entry R f) Z = entry R (fun i => (Wt).A.wr (f i) Z) := by
  have h := (V).pull_wr t (entry R f) Z
  apply ((V).F.iso (t.mul X Z)).hom_epic.cancel.mp
  refine h.symm.trans ?_
  change _ = (V).F.map _ ≫ₐ _
  rw [entry_wr, entry_passive, entry_passive, ← entry_seq, ← entry_seq]
  exact congrArg _ (funext fun i => W.pull_wr t (f i) Z)

theorem boost_wl (Z : N) (f : I → (Wt).arr X Y) :
    (b).active.wl Z (entry R f) = entry R (fun i => (Wt).A.wl Z (f i)) := by
  unfold Active.wl
  rw [boost_wr]
  exact ((entry_seq R _ _).trans (congrArg _ (entry_seq R _ _))).symm

theorem covers_iff {r s : S.Region} (hr : S.Bank r) (f : Mor ((b).eval X) ((b).eval Y)) :
    (b).covers r s f ↔
      ∃ g : I → (Wt).arr X Y, (∀ i, (Wt).stored.Supports r (g i)) ∧ entry R g = f := by
  rw [Extension.rankBoost_covers _ _ _ (marked R r s)]
  simp only [Expand.supports_pull]
  constructor
  · rw [supports_iff, seed]
    intro hf
    have a := bank R hr
    rw [seed] at a
    exact R.lift _ a (Δ (t X)) (Δ (t Y)) f hf
  · rintro ⟨g, hg, rfl⟩
    exact entry_supported R r _ (.of_forall hg)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal
