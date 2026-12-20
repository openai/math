module

public import OAI.NumberTheory.ShaFiniteness.Ops.Gains

/-!
# Cash law at the dense stage

Compare HN flags via gains to get monotonicity even across grids,
hence grid independence. Prove cash translation similarly.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.FS
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : FS D)
    {p : Nat.Primes} (hp : Unram D.K p)
    {Q R : VPlace D.K p → S.State}

include hp

section
variable {g f : Levels} (h : ∀ v, g.Supports (Q v))
include h

lemma gridPrice_mono (k : ∀ v, f.Supports (R v)) (le : Q ≤ R) :
    S.gridPrice g Q ≤ S.gridPrice f R := by
  rw [← S.rawFlag_le_rawFlag, S.raw_gridPrice _ _ hp, S.raw_gridPrice _ _ hp]
  refine (S.tape.atPrice _).compare (S.tape.atPrice _) _ _ (fun _ => Iff.rfl) ?_
  intro X Y hx hy hxy
  have ax := Tape.Small.adm hx
  have ay := Tape.Small.adm hy
  have b := S.rel_bid_le (fun v => (h v).simple) (fun v => (k v).simple) le ax ay hxy
  rw [S.bid_eq h ax, S.bid_eq h ay, S.bid_eq k ax, S.bid_eq k ay] at b
  exact b

lemma gridPrice_congr (k : ∀ v, f.Supports (Q v)) :
    S.gridPrice g Q = S.gridPrice f Q :=
  (S.gridPrice_mono hp h k le_rfl).antisymm (S.gridPrice_mono hp k h le_rfl)

lemma simplePrice_eq : S.simplePrice Q = S.gridPrice g Q := by
  have e : ∃ g : Levels, ∀ v, g.Supports (Q v) := ⟨_,h⟩
  rw [simplePrice, dite_eq_left e]
  exact S.gridPrice_congr hp e.choose_spec h

lemma gridPrice_shift (r : VPlace D.K p → ℝ) (k : ∀ v, f.Supports (shift (Q v) (r v))) :
    S.gridPrice f (fun v => shift (Q v) (r v)) =
      shift (S.gridPrice g Q) (∑ v, v.weight * r v) := by
  apply S.isometry_rawFlag.injective
  rw [S.rawFlag_shift, S.raw_gridPrice _ _ hp, S.raw_gridPrice _ _ hp, shift_shift]
  refine (S.tape.atPrice _).congr (S.tape.atPrice _) _ _ (fun _ => Iff.rfl) ?_
  intro X hx
  have ax := Tape.Small.adm hx
  rw [add_mul, ← add_assoc]
  have b := S.bid_shift (fun v => (h v).simple) r ax
  rw [S.bid_eq k ax, S.bid_eq h ax] at b
  exact b

lemma len_gridPrice : len (S.gridPrice g Q) = ∑ v, v.weight * len (Q v) := by
  rw [← S.len_rawFlag, S.raw_gridPrice _ _ hp, len_shift, S.tape.len_price, S.rate_raw,
    one_mul, ← S.bid_top (fun v => (h v).simple), S.bid_eq h S.tape.adm_top,
    S.tape.len_top, mul_one]

end

lemma simple_cashLaw :
    Ops.CashLaw VPlace.weight {x | Simple x} (S.simplePrice (p := p)) where
  pos := VPlace.weight_pos
  sum_one := VPlace.sum_weight
  sup_mem _ _ := Simple.sup
  shift_mem _ := Simple.shift
  mono Q R hx hy le := by
    obtain ⟨g,h⟩ := exists_common_levels hx
    obtain ⟨f,k⟩ := exists_common_levels hy
    rw [S.simplePrice_eq hp h, S.simplePrice_eq hp k]
    exact S.gridPrice_mono hp h k le
  cash Q hx r := by
    obtain ⟨g,h⟩ := exists_common_levels hx
    obtain ⟨f,k⟩ := exists_common_levels (fun v => (h v).simple.shift (r v))
    rw [S.simplePrice_eq hp k, S.simplePrice_eq hp h]
    exact S.gridPrice_shift hp h r k
  trace Q hx := by
    obtain ⟨g,h⟩ := exists_common_levels hx
    rw [S.simplePrice_eq hp h, S.len_gridPrice hp h]

lemma cashLaw : Ops.CashLaw VPlace.weight Set.univ (S.price (p := p)) :=
  (S.simple_cashLaw hp).extend dense_simple

lemma extension_grid {g : Levels} (h : ∀ v, g.Supports (Q v)) :
    S.price Q = S.gridPrice g Q :=
  ((S.simple_cashLaw hp).cashExtend_eq dense_simple (fun v => (h v).simple)).trans
    (S.simplePrice_eq hp h)

lemma extension_zero : S.price (p := p) 0 = 0 := by
  obtain ⟨g,h⟩ := exists_common_levels (x := (0 : VPlace D.K p → S.State))
    (fun _ => simple_zero)
  apply S.isometry_rawFlag.injective
  rw [S.extension_grid hp h, S.raw_gridPrice _ _ hp, S.rawFlag_zero]
  suffices shift (S.tape.price (S.charges (p := p) g 0)) g.hi =
      shift (S.tape.price []) 0 by simpa
  refine (S.tape.atPrice _).congr (S.tape.atPrice []) _ _ (fun _ => Iff.rfl) ?_
  intro X hx
  change S.tape.deg _ X + _ = S.tape.deg [] X + _
  rw [← S.bid_eq h (Tape.Small.adm hx), S.bid_zero, zero_mul, add_zero]

end OAI.NumberTheory.ShaFiniteness.FS
