module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.LeaguePlay

/-!
# Detecting gone from year degree tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

lemma listen {X : (yard U A).Obj} (x : (harbor U A).Bulk X)
    (k : ∀ n, Tendsto (fun i => (price _).r base (((yard U A).triCat.shift X n) i)) U.f (𝓝 0)) :
    (harbor U A).Gone X := by
  refine ⟨x,?_⟩
  have b (q) : Tendsto (fun i => (price _).r (bell q) (X i)) U.f (𝓝 0) := by
    refine (k q).congr' ?_
    filter_upwards [shift_year X q] with i h
    rw [show base = bell q + q by unfold base bell; ring]
    exact ((price _).r_iso _ h.some).trans (r_move ..)
  obtain ⟨a,c,k⟩ := x.band
  obtain ⟨m,hm⟩ := exists_int_lt a
  let f (p : ℤ) (i) := (price _).mass ((price _).lower p (X i))
  have all (n : ℕ) : Tendsto (f (m+n)) U.f (𝓝 0) := by
    have step q i : (price _).r (bell (-(q+1))) (X i) = f (q+1) i - f q i := by
      erw [bell_measure (integral _)]
      simp [f]
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [k] with i h
      exact ((price _).mass_of_isZero
        ((price _).lower_zero ((price _).high_mono h.1 hm.le))).symm
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      have t := (b (-((m+n)+1))).add ih
      rw [add_zero] at t
      exact t.congr fun i => by rw [step, sub_add_cancel]
  obtain ⟨n,g⟩ := exists_nat_gt (c-m)
  refine (all n).congr' ?_
  filter_upwards [k] with i h
  exact (price _).mass_iso ((price _).lower_low_iso
    ((price _).low_mono h.2 (by push_cast; linarith))).some


omit [Db.Law] in
lemma off {C : TriCat.{0}} {P : Price C} {X} (x : P.Ioc base (base+1) X) {n : ℤ} (h : n ≠ 0) :
    P.r base (C.shift X n) = 0 := by
  rw [← sub_add_cancel base (n:ℝ), r_move]
  rcases show n ≤ -1 ∨ 1 ≤ n by omega with l | l
  · have : (n:ℝ) ≤ -1 := by exact_mod_cast l
    exact P.r_low (P.low_mono x.2 (by linarith))
  · have : (1:ℝ) ≤ n := by exact_mod_cast l
    exact P.r_ge (fun _ k => P.high_mono x.1 (by linarith))

lemma off_skiff (X : Entries A) {n : ℤ} (h : n ≠ 0) :
    ∀ᶠ i in U.f, (price _).r base (((yard U A).triCat.shift (skiff U X) n) i) = 0 := by
  filter_upwards [shift_year (skiff U X) n] with i e
  exact ((price _).r_iso _ e.some).trans (off (lands ..) h)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
