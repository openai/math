module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Calendar
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Rail
import Mathlib.Data.Nat.Prime.Infinite
import OAI.NumberTheory.Langlands.FinPlace.Place

/-!
# Choosing the request
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real
open Incidence Restr Filter

variable {b : Base} {B : FieldAt b}

structure Fixture (B : FieldAt b) (n : ℕ) where
  r : Request B.K B.K
  v : r.V
  place : r.place v = B.v
  rail : Rail r.A
  addr : r.world.addr v = some rail.a
  M : ℝ
  small : Scale b n rail.h M
  big : Scale b (2^n) rail.H M
  sep : Y b n ≤ T (2^n)
  bad : Finset Nat.Primes
  excl : b.excl ⊆ bad
  setup : Sparse.Setup r (T n) bad
  setup_big : Sparse.Setup r (T (2^n)) bad

lemma T_top : Tendsto T atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  have one : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact (t_le_r one).trans (r_le_t (one.trans (t_le_r one)))

private lemma pick (S : Finset Nat.Primes) : ∃ p : Nat.Primes, 29 ≤ p.val ∧ p ∉ S := by
  obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (29 + S.sup Subtype.val)
  refine ⟨⟨p,h⟩, (Nat.le_add_right ..).trans hp, fun he => ?_⟩
  have : p ≤ S.sup Subtype.val := Finset.le_sup (f := Subtype.val) he
  omega

theorem fixture_eventually (b : Base) :
    ∀ᶠ n in atTop, ∀ B : FieldAt b, B.Valid (2^n) → Nonempty (Fixture B n) := by
  obtain ⟨p, hp, ok⟩ := pick b.excl
  let bad := insert p b.excl
  filter_upwards [T_top.eventually (eventually_ge_atTop (logPrime p)),
    T_top.eventually (eventually_ge_atTop (bad.card : ℝ)), schedule b]
    with n high size sch B hB
  obtain ⟨N, h, M, small, big, sep⟩ := sch
  let p₀ := B.v.p
  let r : Request B.K B.K := {
    le := le_rfl
    anchor := p
    primes := insert p₀ (need B.K (T n) ∪ need B.K (T (2^n)))
    coords := {p₀}
  }
  let v : r.V := ⟨B.v, (r.mem_places _).mpr (Finset.mem_insert_self ..)⟩
  have cm : p₀ ∈ r.coords := Finset.mem_singleton_self _
  let rail : Rail r.A := ⟨some ⟨p₀, cm⟩, none, by simp, N, h, small.pos⟩
  have ur (q : Nat.Primes) (hq : q ∉ b.excl) :
      (FinPlace.ratEquiv.symm q).Unram B.K := hB.unram _ (by simpa)
  have okr : r.Valid := ⟨hp, ur p ok⟩
  have inc : b.excl ⊆ bad := Finset.subset_insert _ _
  have setup (w : ℝ) (ge : T n ≤ w) (req : need B.K w ⊆ r.primes) :
      Sparse.Setup r w bad :=
    ⟨okr, high.trans ge, req, fun q hq => ur q (fun e => hq (inc e)),
      Finset.mem_insert_self .., size.trans ge⟩
  refine ⟨⟨r, v, B.v.below_refl _, rail, ?_, M, small, big, sep, bad, inc,
    setup _ le_rfl ?_, setup _ (T_mono (big_ge _)) ?_⟩⟩
  · change r.addr p₀ = _
    rw [Request.addr, dite_eq_left cm]
  · exact fun _ hq => Finset.mem_insert_of_mem (Finset.mem_union_left _ hq)
  · exact fun _ hq => Finset.mem_insert_of_mem (Finset.mem_union_right _ hq)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
