/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Scale
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

namespace Scale
open Growth

private theorem dense_aux (G : Scale) (b : ℝˢ) (hp : 0 < b)
    (h : 1 ≺ₐ[G.v] b) (hb : b ≼ₐ[horizonH] 1) :
    ∃ H, G < H ∧ 1 ≺ₐ[H.v] b := by
    have g : 1 < G.v := by trop
    obtain ⟨t,ht⟩ := saturation
      (fun n t => 2 ≤ t ∧ G.v ^ n < t ∧ t ^ n < b)
      (by intro; legal) (by
        intro n
        refine ⟨G.v ^ (n+1),fun m hm => ⟨?_,pow_lt_pow_right₀ g (by omega),?_⟩⟩
        · exact G.two_le.trans (le_self_pow₀ g.le (by omega))
        · have := ((show G.Mod G.v by trop).pow (n+1)).pow m
          trop)
    have u : 1 ≺ₐ[t] b := by
      have ht2 := (ht 0).1
      intro ⟨n,h⟩
      apply not_le_of_gt (ht n).2.2
      simpa [abs_of_pos (show 0 < b by trop), abs_of_pos (show 0 < t by trop),
        max_eq_right ht2] using h

    refine ⟨of t, ?_, by trop⟩
    · rw [← not_le, of_le, mod_iff]
      exact fun ⟨n,h⟩ => (not_lt_of_ge h) ((ht n).2.1.trans_le (le_abs_self _))


/-- Between any two scales there is another. -/
instance : DenselyOrdered Scale where
  dense G H h := by
    obtain ⟨K,lo,hi⟩ := dense_aux G H.v (by trop) h (by trop [H.below])
    exact ⟨K,lo,hi⟩

instance : NoMaxOrder Scale where
  exists_gt G := by
    obtain ⟨K,lo,_⟩ := dense_aux G horizonH (by trop) G.below (by trop)
    exact ⟨K,lo⟩

def mid (G H : Scale) : Scale := if h : G < H then (exists_between h).choose else G

@[trop_trigger v] theorem mid_gap {G H} (h : G < H) :
    (1 ≺ₐ[G.v] (mid G H).v) ∧ (1 ≺ₐ[(mid G H).v] H.v) := by
  unfold mid
  rw [dite_eq_left h]
  exact (exists_between h).choose_spec

end Scale

end OAI.NumberTheory.RankCircuits.NSA
