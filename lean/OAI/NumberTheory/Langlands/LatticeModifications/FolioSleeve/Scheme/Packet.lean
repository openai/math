module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Parcel
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Tax

/-!
# Bills into fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum

variable {S : Scheme} {d : Draft} {T : Tray} {t : Token} {A : Tokens}

lemma flake {Y} (g : Y ∈ S.dust d A) : ∃ t ∈ snow A, Y ∈ (S.stroke d t).grains := by
  obtain ⟨_,m,h⟩ := mem_biUnion.mp g
  obtain ⟨_,e⟩ := dusty h
  exact ⟨_,mem_snow.mpr ⟨m,fun f => f _ e⟩,h⟩

def price (S : Scheme) (d : Draft) (A : Tokens) : ℝ :=
  ∑ t ∈ snow A, (1 + (S.stroke d t).foot)

def premium (S : Scheme) (d : Draft) (t : Token) : ℝ :=
  1 + (S.stroke d t).foot - (S.stroke d t).debit

def margin (S : Scheme) (d : Draft) (A : Tokens) : ℝ :=
  ∑ t ∈ snow A, S.premium d t

structure Packet (S : Scheme) (d : Draft) (T : Tray) (s : ℕ) (A : Tokens) : Prop extends
    Bill T s A where
  nonempty : A.Nonempty
  legible : S.Legible d T

namespace Packet

variable {s : ℕ} (pack : S.Packet d T s A)
include pack

lemma owes : (snow A).Nonempty :=
  nonempty_iff_ne_empty.mpr fun e => pack.nonempty.ne_empty (pack.toBlank.eq_empty e)

lemma parcel (a : t ∈ snow A) : S.Parcel d T t (S.tint s) := by
  obtain ⟨_,e⟩ := snow_dust a
  have m := snow_sub _ a
  exact ⟨pack.legible,pack.valid m,by rw [e,pack.legible.dust_shape (pack.valid m) e,
    pack.slot _ m]⟩

lemma tint_ne : (S.tint s).Nonempty := by
  obtain ⟨_,a⟩ := pack.owes
  rw [← (pack.parcel a).face]
  exact band_nonempty _

lemma pays : width (S.base d A) = ray (S.tint s) (S.price d A) := by
  funext c
  have zero : (∑ t ∈ A, (t.width c : ℝ)) = 0 := by
    rw [← Rat.cast_sum,← Tokens.width,pack.nil]; simp
  let extra (t : Token) := if c ∈ S.tint s then 1 + (S.stroke d t).foot else 0
  have tot : (∑ t ∈ snow A, extra t) = ray (S.tint s) (S.price d A) c := by
    by_cases h : c ∈ S.tint s <;> simp [h,extra,ray,price]
  classical
  rw [width_sum,← tot,← zero_add (∑ t ∈ snow A, extra t),← zero,snow,sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun t m => ?_
  split
  · rename_i n
    have p := pack.parcel (mem_snow.mpr ⟨m,n⟩)
    rw [p.nominal,p.base,ray]
    unfold extra
    split <;> ring
  · rename_i n
    have dry : t.Dry := not_not.mp n
    rcases dry.width_cases with e|⟨_,_,_,e⟩
    · simp [base_one,paid_dry _ _ dry,width,Badges.width,e]
    · exact (pack.unmarked _ m _ _ e).elim

lemma margin_eq {c} (k : c ∈ S.tint s) :
    S.price d A - S.debit d A c = S.margin d A := by
  have partialDebt :
      ∑ t ∈ snow A, S.debit d {t} c = ∑ t ∈ A, S.debit d {t} c := by
    refine sum_subset (snow_sub _) fun t m z => ?_
    have dry : t.Dry := not_not.mp fun n => z (mem_snow.mpr ⟨m,n⟩)
    simp [debit,dust_one,grains_dry _ _ dry]
  rw [price,debit_sum,← partialDebt,← sum_sub_distrib]
  exact sum_congr rfl fun _ m => by rw [(pack.parcel m).charge,ray,ite_eq_left k,premium]

end Packet
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
