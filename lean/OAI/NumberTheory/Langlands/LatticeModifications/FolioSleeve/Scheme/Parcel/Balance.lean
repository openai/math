module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Parcel.Companion

/-!
# Dust variance and absolute price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum

variable {S : Scheme} {d : Draft} {T : Tray} {t : Token} {F : Face}

namespace Parcel

variable (p : S.Parcel d T t F) (l : S.lights t)
include p l

lemma grain_size {Y} (g : Y ∈ (S.stroke d t).grains) :
    size d Y = F.card * (S.fan t.slot * coin d) := size_of_ray (p.grain_breadth l g)

lemma variance (c) :
    S.variance d {t} c =
      if c ∈ F then 2 * (S.fan t.slot : ℝ)^2 * coin d else 0 := by
  rw [Scheme.variance,dust_one,
    sum_congr rfl (fun _ g => congrArg (· ^ 2) (p.grain_breadth l g c)),
    sum_const,p.many l,nsmul_eq_mul]
  split
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    linear_combination 2 * (S.fan t.slot : ℝ)^2 * coin d * coin_total d
  · simp

lemma tabulate (gross) : S.cost d gross {t} = S.tab d gross t := by
  have val Y (g : Y ∈ (S.stroke d t).grains) :
      (if gross then size d Y else size d Y / S.arity Y) =
        F.card * (if gross then (S.fan t.slot : ℝ) else 1) * coin d := by
    rw [p.grain_size l g,p.grain_arity l g]
    split
    · ring
    · field_simp
  rw [cost,base_one,size_of_ray (p.paid l),dust_one,sum_congr rfl val,
    sum_const,p.many l,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,tab,p.kind]
  dsimp only
  linear_combination
    2 * (F.card : ℝ) * (if gross then (S.fan t.slot : ℝ) else 1) * coin_total d

end Parcel
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
