module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Figures
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Additivity

/-!
# A dust atom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum

variable {S : Scheme} {d : Draft} {T : Tray} {t : Token} {F : Face}

/-- One dust token. -/
structure Parcel (S : Scheme) (d : Draft) (T : Tray) (t : Token) (F : Face) : Prop where
  ok : S.Legible d T
  mem : t ∈ T.kit.tokens
  kind : t.kind = .dust F

lemma dusty {Y} (g : Y ∈ (S.stroke d t).grains) : ∃ F, t.kind = .dust F := by
  by_contra! n
  rw [grains_dry _ _ n] at g
  exact notMem_empty _ g

namespace Parcel

variable (p : S.Parcel d T t F) {Y : Badges}
include p

lemma shape : F = S.tint t.slot := p.ok.dust_shape p.mem p.kind

lemma face : band (S.stroke d t).token = F :=
  band_dust (p.ok.names.listed p.mem).2 p.kind

lemma nominal (c) : (t.width c : ℝ) = if c ∈ F then -1 else 0 := by
  rw [Token.width_of_dust p.kind,p.shape]
  by_cases h : c.1 = t.slot <;> by_cases k : c ∈ S.shape <;> simp [tint,Face.mem_onSlots,h,k]

lemma base : width (S.base d {t}) = ray F (S.stroke d t).foot := by
  rw [base_one,Stroke.paid_ray (S.valid ..),p.face]

lemma grain (g : Y ∈ (S.stroke d t).grains) :
    width Y = ray F (S.stroke d t).bite := by
  rw [Stroke.grain_ray (S.valid ..) g,p.face]

lemma nonempty : (S.stroke d t).grains.Nonempty := by
  rw [← card_pos,Stroke.count]
  rw [stroke,p.kind]
  simp only
  split
  · exact Nat.mul_pos (by decide) (Easel.dials d).M_pos
  · exact count_pos d _

lemma chips (g : Y ∈ (S.stroke d t).grains) : S.arity Y = (S.stroke d t).p.w := by
  have lane {x} (k : x ∈ Y) : x.lane = t.addr.lane := Stroke.lane_eq (Stroke.grains_sub g k)
  have wick {x} (k : x ∈ Y) : eligible x = t.wick := by
    obtain ⟨_,_,_,_,_,rfl⟩ := Stroke.core (Stroke.grains_sub g k)
    let : Nonempty Request := ⟨.aux 0 (0,0) 1 0⟩
    simp only [eligible,Request.badge]
    rw [Function.leftInverse_invFun Request.enc.injective _]
    rfl
  have e : S.Color Y ↔ S.lights t := by
    constructor
    · rintro ⟨_,m,h⟩
      rwa [lane m,wick m] at h
    · intro l
      obtain ⟨i,_,rfl⟩ := mem_image.mp g
      obtain ⟨_,m⟩ := (S.stroke d t).grain_ne i
      exact ⟨_,m,by rw [lane m,wick m]; exact l⟩
  by_cases l : S.lights t <;>
    simp [arity,e,l,p.ok.grain_slots p.mem g,stroke,p.kind,litDust,unlitDust]

lemma charge : S.debit d {t} = ray F (S.stroke d t).debit := by
  funext c
  have val (Y) (g : Y ∈ (S.stroke d t).grains) :
      width Y c / S.arity Y = ray F (S.stroke d t).chip c := by
    rw [p.grain g,p.chips g,ray,ray]
    split
    · rw [Stroke.bite,mul_div_cancel_left₀ _ (by positivity)]
    · rw [zero_div]
  rw [debit,dust_one,sum_congr rfl val,sum_const,nsmul_eq_mul,Stroke.count,ray,ray]
  split
  · rfl
  · rw [mul_zero]

end Parcel
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
