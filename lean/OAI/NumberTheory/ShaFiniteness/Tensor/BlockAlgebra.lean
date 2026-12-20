module

import OAI.NumberTheory.ShaFiniteness.Flags.LayeredEq
public import OAI.NumberTheory.ShaFiniteness.Tensor.Block

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace BlockSystem

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

include S in
lemma normalized : rate (F L) = 1 := (rate_F L).trans S.total_eq

variable {A B : Set ℕ} {x x' y y' : F L}

lemma pair_eq (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y :=
  pair_eq_prod₂ S.normalized x y fun _ _ => S.indep h (hx _) (hy _)

lemma rotates (h : Disjoint A B) (hx : S.On A x) (hx' : S.On A x') (hy : S.On B y) :
    Rotates x x' y := by
  rw [Rotates, S.pair_eq h (hx.cadd hx') hy, S.pair_eq h hx hy, S.pair_eq h hx' hy, len_cadd,
    add_mul]

lemma rotates_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    Rotates (cadd x y) x' y' := by
  rw [Rotates, move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle, S.rotates h hx hx' hy',
    (S.rotates h.symm hy hy' hx).cycle.cycle]
  ring

lemma interchange (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') := by
  rw [← (S.rotates_rect h hx hy hx' hy').assoc, move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle.assoc]

lemma pair_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    pair (cadd x y) (cadd x' y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  rw [pair_comm, (S.rotates_rect h hx hy hx' hy').cycle,
    pair_comm x', pair_comm y', (S.rotates h hx' hx hy).cycle,
    (S.rotates h.symm hy hy' hx).cycle.cycle, S.pair_eq h hx hy', S.pair_eq h.symm hy hx']
  ring

/-- Centering on one side kills the mixed terms. -/
lemma pair_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hx0 : len x = 0) (hy0 : len y = 0) :
    pair (cadd x y) (cadd x' y') = pair x x' + pair y y' := by
  rw [S.pair_rect h hx hy hx' hy', hx0, hy0]
  ring

/-- Squared distances add if the two flags in the first block have the same mean.
No hypothesis on the means of the second block. -/
lemma dist_sq_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hxx' : len x = len x') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq,
    S.pair_rect h hx hy hx' hy', size_sq_cadd, size_sq_cadd,
    S.pair_eq h hx hy, S.pair_eq h hx' hy', hxx']
  ring

lemma chord_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') (t) :
    chord (cadd x y) (cadd x' y') t = cadd (chord x x' t) (chord y y' t) := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, dil_cadd, dil_cadd]
  exact S.interchange h (hx.dil _) (hy.dil _) (hx'.dil _) (hy'.dil _)

/-- Combine two classical families supported on disjoint blocks. -/
lemma flat (h : Disjoint A B) {X Y : Set (F L)} (hX : ConeFlat X) (hY : ConeFlat Y) :
    ∃ Z : Set (F L), MaxFlat Z ∧
      (∀ x ∈ X, S.On A x → x ∈ Z) ∧
      (∀ y ∈ Y, S.On B y → y ∈ Z) := by
  let Z := {z | ∃ x ∈ X, S.On A x ∧ ∃ y ∈ Y, S.On B y ∧ cadd x y = z}
  suffices ConeFlat Z by
    obtain ⟨T, incl, hT⟩ := this.exists_max
    exact ⟨T, hT,
      fun x fx hx => incl ⟨x, fx, hx, 0, hY.zero_mem, S.on_zero B, cadd_zero _⟩,
      fun y fy hy => incl ⟨0, hX.zero_mem, S.on_zero A, y, fy, hy, zero_cadd _⟩⟩
  constructor
  · exact ⟨0, hX.zero_mem, S.on_zero A, 0, hY.zero_mem, S.on_zero B, cadd_zero _⟩
  · rintro _ ⟨x, fx, hx, y, fy, hy, rfl⟩ t
    rw [dil_cadd]
    exact ⟨_, hX.dil_mem fx t, hx.dil _, _, hY.dil_mem fy t, hy.dil _, rfl⟩
  · rintro _ _ ⟨x, fx, hx, y, fy, hy, rfl⟩ ⟨x', fx', hx', y', fy', hy', rfl⟩
    rw [S.interchange h hx hy hx' hy']
    exact ⟨_, hX.cadd_mem fx fx', hx.cadd hx', _, hY.cadd_mem fy fy', hy.cadd hy', rfl⟩
  · rintro _ _ _ ⟨x, fx, hx, y, fy, hy, rfl⟩ ⟨x', fx', hx', y', fy', hy', rfl⟩
      ⟨u, fu, hu, v, fv, hv, rfl⟩
    rw [S.interchange h hx hy hx' hy', S.pair_rect h (hx.cadd hx') (hy.cadd hy') hu hv,
      S.pair_rect h hx hy hu hv, S.pair_rect h hx' hy' hu hv,
      hX.linear fx fx' fu, hY.linear fy fy' fv, len_cadd, len_cadd]
    ring

lemma flat_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    ∃ Z : Set (F L), MaxFlat Z ∧ x ∈ Z ∧ y ∈ Z ∧ x' ∈ Z ∧ y' ∈ Z := by
  obtain ⟨_, hX, fx, fx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨_, hY, fy, fy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z, hZ, xz, yz⟩ := S.flat h hX.flat hY.flat
  exact ⟨Z, hZ, xz _ fx hx, yz _ fy hy, xz _ fx' hx', yz _ fy' hy'⟩

end BlockSystem
end OAI.NumberTheory.ShaFiniteness
