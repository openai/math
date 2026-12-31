module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Currency
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Stroke.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Slots
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Calendar

/-!
# Lit and unlit group formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum
open Easel (dials)

variable {S : Scheme} {d : Draft} {t : Token} {F : Face}

/-- Lit measurements, in scaled units. -/
structure Shine (d : Draft) (f : ℕ+) (b : Stroke) : Prop where
  many : b.p.g = 2 * (dials d).M
  coins : scale d * b.chip = coin d
  pieces : scale d * b.p.head = coin d / 4
  chips : b.p.w = f
  paid : scale d * b.foot = 1

namespace Shine

variable {f : ℕ+} {b : Stroke} (h : Shine d f b)
include h

lemma bite : scale d * b.bite = f * coin d := by
  rw [Stroke.bite,mul_left_comm,h.coins,h.chips]

lemma debt : scale d * b.debit = 2 := by
  rw [Stroke.debit,mul_left_comm,h.coins,h.many]
  push_cast
  rw [mul_assoc,coin_total,mul_one]

lemma net : scale d * (b.foot - b.debit) = -1 := by
  rw [mul_sub,h.paid,h.debt]
  norm_num

end Shine

lemma shine (S : Scheme) (d : Draft) (e : t.kind = .dust F) (l : S.lights t) :
    Shine d (S.fan t.slot) (S.stroke d t) := by
  have sd := (scale_pos d).ne'
  simp only [stroke,e,l,ite_true,litDust]
  constructor
  · rfl
  · rw [Stroke.chip,scale]
    rw [scale] at sd
    simp [coin]
    field_simp
  · rw [scale] at sd ⊢
    rw [Rat.cast_div,Rat.cast_mul,coin]
    push_cast
    field_simp
  · rfl
  · rw [Stroke.foot,Easel.Pigment.foot,← Nat.cast_add_one]
    dsimp only
    rw [Nat.sub_add_cancel (by have := (dials d).M_pos; omega)]
    rw [scale] at sd ⊢
    push_cast
    field_simp
    exact coin_total d

/-- Unlit measurements, in ordinary units. -/
structure Shade (d : Draft) (k : ℕ) (b : Stroke) : Prop where
  bite : b.bite = crumb d k
  debt : b.debit = 1
  paid : b.foot = β d k

lemma shade (S : Scheme) (d : Draft) (e : t.kind = .dust F) (l : ¬ S.lights t) :
    Shade d F.card (S.stroke d t) := by
  constructor
  · simp [Stroke.bite,Stroke.chip,stroke,e,l,unlitDust,crumb]
  · simpa [Stroke.debit,Stroke.chip,stroke,e,l,unlitDust,crumb] using count_crumb d F.card
  · simp [Stroke.foot,Easel.Pigment.foot,stroke,e,l,unlitDust,β]

lemma valid (S : Scheme) (d : Draft) (t) : (S.stroke d t).p.Valid := by
  cases e : t.kind with
  | mark | step =>
    simp [stroke,Easel.Pigment.Valid,e,Token.fee₀,thin_pos,mesh_pos]
  | dust F =>
    by_cases l : S.lights t
    · simp only [stroke,e,l,ite_true,litDust,Easel.Pigment.Valid]
      exact ⟨div_pos (dials d).z_pos (mul_pos (by norm_num) (amp_pos _)),
        div_pos (dials d).z_pos (amp_pos _)⟩
    · simp only [stroke,e,l,unlitDust,Easel.Pigment.Valid]
      exact ⟨Rat.cast_pos.mp (β_pos d F.card),Rat.cast_pos.mp (crumb_pos d F.card)⟩

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
