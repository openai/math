module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Game

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

variable {K : Type} [Field K] {Ω : Type}

/-- Cut relation on a watch. -/
abbrev Watch.Take (w : Watch K Ω) (l : Line) (a : ℝ) (x y : Ω → K) :=
  w.R.Matches (w.R.high l a) (w.e x) (w.e y)

/-- Box relation on a watch. -/
abbrev Watch.Box (w : Watch K Ω) (l : Line) (a b : ℝ) (x y : Ω → K) :=
  w.R.Matches (w.R.box l a b) (w.e x) (w.e y)

namespace Game

open Real

variable (G : Game K) [G.Live] {g : ℝ} {x : G.Signal}

/-- Take a slope cut. -/
theorem take_int (hg : 1 ≤ g) (hx : Integer g x) (l : Line) (t : ℝ) :
    G.Get g (fun U => ∃ y, Integer (32*g) y ∧ ∀ w ∈ U, w.Take l t x y) := by
  refine (Live.split (G := G) hg hx l t).map ?_
  rintro U ⟨u,v,rfl,hu,_,h⟩
  refine ⟨u,hu,?_⟩
  intro w hw
  unfold Watch.Take
  rw [map_add]
  exact Stage.matches_split (h w hw).1 (h w hw).2 (by lcash) (by lcash)

/-- Split at zero, with oriented branch. -/
theorem scatter (hg : 1 ≤ g) (hx : Integer g x) (l : Line) :
    G.Get g (fun U => ∃ f : Bool → G.Signal, (∑ u, f u) = x ∧
      (∀ u, Integer (32*g) (f u)) ∧
      ∀ w ∈ U, ∀ u, w.Take (l.turn u) 0 x (f u) ∧
        w.Slope (l.turn u) (exp (-32*g)) (f u)) := by
  refine (Live.split (G := G) hg hx l 0).map ?_
  rintro U ⟨u,v,rfl,hu,hv,h⟩
  simp only [neg_zero,zero_add] at h
  refine ⟨fun a => if a then v else u, by simp [add_comm], ?_, ?_⟩
  · rintro (_|_)
    · exact hu
    · exact hv
  intro w hw
  obtain ⟨hu,hv⟩ := h w hw
  unfold Watch.Take
  rw [map_add]
  rintro (_|_)
  · exact ⟨Stage.matches_split hu hv (exp_pos _) (by lcash),hu⟩
  · rw [add_comm]
    exact ⟨Stage.matches_split (b := exp (-32*g)) hv (by rwa [Line.turn_true,neg_neg]) (exp_pos _) (by lcash),hv⟩



lemma telescope {A : Type*} [AddCommGroup A] (f : ℤ → A) {a b : ℤ} (h : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k+1)) = f a - f b := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hb ih =>
    have e : Finset.Ico a (b+1) = insert b (Finset.Ico a b) := by
      ext; simp; omega
    rw [e,Finset.sum_insert (by simp),ih,add_comm,sub_add_sub_cancel]

/-- Bin a small integer signal, with box property at tests seeing
strictly tighter slope bounds. -/
lemma bin (hg : 1 ≤ g) (hx : Integer g x) (l : Line)
    (t : ℤ → ℝ) (ht : Monotone t) (a b : ℤ) (e : a < b)
    (cnt : (b:ℝ)-a ≤ exp g) :
    G.Get g (fun U =>
      ∃ f : ℤ → G.Signal,
        (∑ k ∈ Finset.Ico a b, f k) = x ∧
        (∀ k, k ∉ Finset.Ico a b → f k = 0) ∧
        (∀ k, Integer (65*g) (f k)) ∧
        ∀ w ∈ U, ∀ s r, t a < s → -r < t b →
          w.Slope l s x → w.Slope (-l) r x →
          ∀ k, w.Box l (t k) (t (k+1)) x (f k)) := by
  refine (Get.batchOn (s := Finset.Ico a b)
    (fun k _ => G.take_int (show 1 ≤ 2*g by cash) (hx.mono (by cash)) l (t k))
    g ?_).map ?_

  · rw [Int.card_Ico]; lcash [Int.toNat_of_nonneg (show 0 ≤ b - a by omega)]
  intro U h
  choose! y hy cut using h
  let z k := if k ≤ a then x else if b ≤ k then 0 else y k
  refine ⟨fun k => z k - z (k+1), ?_, ?_, ?_, ?_⟩
  · simpa [z,e.not_ge] using telescope z e.le
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    apply sub_eq_zero.mpr
    dsimp [z]
    split_ifs <;> first | rfl | omega
  · have hz k : Integer (32*(2*g)) (z k) := by
      dsimp [z]
      split_ifs
      · exact hx.mono (by cash)
      · exact .zero
      exact hy k (Finset.mem_Ico.mpr (by omega))
    exact fun k => ((hz _).sub (hz _)).mono (by cash)
  · intro w hw s r hs hr hl hu
    have hz k : w.Take l (t k) x (z k) := by
      dsimp [z]
      split_ifs with ha hb
      · exact hl.all ((ht ha).trans_lt hs)
      · unfold Watch.Take
        rw [map_zero]
        exact hu.none (hr.trans_le (ht hb))
      exact cut k (Finset.mem_Ico.mpr (by omega)) w hw
    intro k
    change w.Box _ _ _ _ (_ - _)
    unfold Watch.Box
    rw [map_sub]
    exact (hz k).diff (hz (k+1))

end Game
end OAI.NumberTheory.RankCircuits.Sharp
