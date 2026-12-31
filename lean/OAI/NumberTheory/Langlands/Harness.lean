module

public import OAI.NumberTheory.Langlands.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-!
# Integral split coordinates
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "f" => algebraMap A R

lemma range_of_isInt {x : R} (h : ∀ d, IsInt d x) : x ∈ (f).range := by
  choose a ha using fun d => h (d * logP p)
  have hat (d) : x - f (a d) ∈ Witt.Frame.ideal _ _ d := by
    simpa only [ideal,mul_div_cancel_right₀ _ (logP_pos p).ne'] using ha d
  obtain ⟨b,hb⟩ := Witt.bracket_complete a (fun {s t} h => by
    rw [← Witt.Frame.algebraMap_mem_ideal,map_sub]
    simpa using sub_mem (hat s) (Witt.Frame.ideal_anti h (hat t)))
  refine ⟨b, sub_eq_zero.mp (Witt.Frame.sep (fun s => ?_))⟩
  have hm := Witt.Frame.algebraMap_mem_ideal.mpr (hb s)
  rw [map_sub] at hm
  simpa using sub_mem hm (hat s)

lemma all_subAt_iff {x y : Fr p ι} :
    (∀ d, SubAt d x y) ↔ ∀ i j, (y⁻¹ * x).val i j ∈ (f).range :=
  ⟨fun h i j => range_of_isInt fun d => h d i j, fun h d i j => by
    obtain ⟨_,e⟩ := h i j; rw [← e]; exact isInt_algebraMap _⟩

lemma all_mate_iff {x y : Fr p ι} :
    (∀ d, Mate d x y) ↔ ∃ m : GL ι A, GeneralLinearGroup.map f m = x⁻¹ * y := by
  unfold Mate
  rw [forall_and,all_subAt_iff,all_subAt_iff]
  constructor
  · rintro ⟨h,k⟩
    choose a ha using k; choose b hb using h
    let φ := (f).mapMatrix (m := ι)
    have inj : Function.Injective φ := fun _ _ e => Matrix.ext fun i j =>
      Witt.Frame.algebraMap_injective (congrArg (fun m => m i j) e)
    have ha' : φ (of a) = (x⁻¹ * y).val := Matrix.ext ha
    have hb' : φ (of b) = (y⁻¹ * x).val := Matrix.ext hb
    refine ⟨⟨of a, of b, inj ?_, inj ?_⟩, Units.ext ha'⟩ <;>
      rw [map_mul,ha',hb',map_one,← Units.val_mul,mul_assoc,mul_inv_cancel_left,
        inv_mul_cancel,Units.val_one]
  · rintro ⟨m,e⟩
    rw [← show (x⁻¹ * y)⁻¹ = y⁻¹ * x by simp, ← e, ← map_inv]
    exact ⟨fun i j => ⟨_,rfl⟩,fun i j => ⟨_,rfl⟩⟩

end OAI.NumberTheory.Langlands.Fr

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Fr Coil

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p) [HaveBridge]

lemma integral_Bf (d) : Mate d l.Bf 1 :=
  mate_one_iff.mpr ⟨l.bridge.int _,l.bridge.intInv _⟩

lemma integral_splitBasis (b d) : Mate d (l.splitBasis b) 1 := by
  cases b
  · exact l.integral_Bf d
  · exact Mate.refl _

lemma loom {D : ℕ} (h : l.perm ^ D = 1) : l.Loom D := by
  refine ⟨fun b => ?_,l.integral_splitBasis⟩
  cases b
  · exact l.bridge.twist_self (by rw [zpow_neg,zpow_natCast,h,inv_one])
  · exact map_one _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
