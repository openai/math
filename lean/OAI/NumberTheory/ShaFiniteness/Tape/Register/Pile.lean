module

public import OAI.NumberTheory.ShaFiniteness.Tape.Generic

/-!
# Finite trains of sections in a slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D}

namespace Trains

variable (q : Nat.Primes) (p : ℝ) (s : S.menu) {d d' : ℝ}

/-- Repeat `U` in the slot with pitch `p`, using q-powers to shift. -/
def pile (U : (S.V d).obj.Cut) : ℕ → (S.slot s).obj.Cut
  | 0 => ⊥
  | k+1 => (S.ev s d).map U ⊔ ((S.slot s).vert (D.pow q p)).map (pile U k)

lemma pile_mono (U : (S.V d).obj.Cut) : Monotone (pile q p s U) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih => exact sup_le_sup_left (Hom.map_mono _ ih) _

@[simp] lemma pile_bot (d) (n) : pile q p s (d := d) ⊥ n = ⊥ := by
  induction n <;> simp [pile, *]

lemma pile_sup (U V : (S.V d).obj.Cut) (n) :
    pile q p s (U ⊔ V) n = pile q p s U n ⊔ pile q p s V n := by
  induction n with
  | zero => simp [pile]
  | succ n ih =>
    simp only [pile, ih, Hom.map_sup]
    ac_rfl

lemma pile_send (U : (S.V d).obj.Cut) {f : D.R} (hf : f.Good D.n)
    (hw : d + f.cost D.n ≤ d') (n) :
    pile q p s ((S.send f d d').map U) n =
      ((S.slot s).vert f).map (pile q p s U n) := by
  have c : Commute ((S.slot s).vert (D.pow q p)) ((S.slot s).vert f) :=
    (S.slot s).vert_pow_commute (D.rat_lift hf.rat) _ _
  induction n with
  | zero => simp [pile]
  | succ n ih =>
    rw [pile, pile, ih, ← Hom.comp_map, S.ev_send s hf hw, Hom.comp_map,
      ← Hom.mul_map, c.eq, Hom.mul_map, Hom.map_sup]

variable {p}

/-- Lift a train to a fitting-width section of predictable length,
respecting prescribed modules. -/
lemma pile_model (hp : 0 ≤ p) (hd : d ≤ p) {U : (S.V d).obj.Cut}
    {T} (hT : S.Module T) (hU : U ≤ T d) (n : ℕ) :
    ∃ V ≤ T (n*p), (S.ev s _).map V = pile q p s U n ∧ len V = n*len U := by
  induction n with
  | zero => exact ⟨⊥,bot_le,Hom.map_bot _,by simp⟩
  | succ n ih =>
    obtain ⟨V,hV,e,l⟩ := ih
    have hn : 0 ≤ (n:ℝ)*p := by positivity
    let w : ℝ := (n.succ:ℝ)*p
    have hw : w = p + n*p := by dsimp [w]; push_cast; ring
    have a : p ≤ w := by rw [hw]; simpa
    have b : (n:ℝ)*p + p ≤ w := by rw [hw, add_comm]
    refine ⟨(S.send 1 p w).map ((S.send 1 d p).map U) ⊔
      (S.send (D.pow q p) _ w).map V, ?_, ?_, ?_⟩
    · exact sup_le ((Hom.map_mono _ ((Hom.map_mono _ hU).trans
        (hT.one hd))).trans (hT.one a))
        ((Hom.map_mono _ hV).trans (hT.pow q hp b))
    · rw [Hom.map_sup, ← Hom.comp_map, S.ev_send_one s a,
        ← Hom.comp_map, S.ev_send_one s hd, ← Hom.comp_map,
        S.ev_send s (D.good_pow q hp) (D.wc_pow q hp b), Hom.comp_map, e, pile]
    · rw [S.len_radix q hp hn hw, Hom.len_map_of_injective (S.send_one_inj hd), l]
      push_cast; ring

end Trains

end OAI.NumberTheory.ShaFiniteness.Tape
