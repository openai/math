module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Parcel
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.FaceValue
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Lead

/-!
# One companioned group
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum
open Easel (dials)

variable {S : Scheme} {d : Draft} {T : Tray} {t : Token} {F : Face}

namespace Parcel

variable (p : S.Parcel d T t F) (l : S.lights t)
include p l

lemma lit : Shine d (S.fan t.slot) (S.stroke d t) := S.shine d p.kind l

lemma paid (c) : breadth d (S.stroke d t).paid c = if c ∈ F then 1 else 0 := by
  rw [breadth_eq,← base_one,p.base,ray]
  split
  · exact (p.lit l).paid
  · rw [mul_zero]

lemma pieces (x) (m : x ∈ (S.stroke d t).paid) : scale d * x.q = coin d / 4 := by
  rw [Stroke.paid_q (S.valid ..) m]
  exact (p.lit l).pieces

variable {Y : Badges}

lemma grain_breadth (g : Y ∈ (S.stroke d t).grains) (c) :
    breadth d Y c = if c ∈ F then S.fan t.slot * coin d else 0 := by
  rw [breadth_eq,p.grain g,ray]
  split
  · exact (p.lit l).bite
  · rw [mul_zero]

lemma grain_arity (g : Y ∈ (S.stroke d t).grains) : S.arity Y = S.fan t.slot :=
  (p.chips g).trans (p.lit l).chips

lemma chip_sizes (g : Y ∈ (S.stroke d t).grains) (x) (m : x ∈ Y) :
    scale d * x.q = coin d := by
  rw [Stroke.grain_q (S.valid ..) g m]
  exact (p.lit l).coins

lemma net (c) : S.net d {t} c = if c ∈ F then -1 else 0 := by
  rw [as_net,p.base,p.charge,ray,ray]
  split
  · exact (p.lit l).net
  · simp

lemma many : (S.stroke d t).grains.card = 2 * (dials d).M :=
  (Stroke.count _).trans (p.lit l).many

lemma companions : S.Companions d T t F where
  many := p.many l
  chips := (p.lit l).chips
  each _ g := ⟨p.grain_arity l g,p.grain_breadth l g⟩
  paid := p.paid l
  chip_sizes _ g := p.chip_sizes l g
  pieces := p.pieces l
  chip_count _ g _ k :=
    breadth_count (by rw [p.grain_breadth l g,ite_eq_left k]) (coin_pos _) (p.chip_sizes l g)
  piece_count _ k := by
    refine breadth_count ?_ (div_pos (coin_pos _) (by norm_num)) (p.pieces l)
    rw [p.paid l,ite_eq_left k,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc',mul_assoc,coin_total]
    norm_num
  faster _ g _ x _ y := faster _ g x y
  group := p.net l

end Parcel
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
