module

public import OAI.NumberTheory.Langlands.Recording.Console.Hiss
public import OAI.NumberTheory.Langlands.Recording.Console.Treble
public import OAI.NumberTheory.Langlands.Recording.Console.Outer

/-! Returning through a cheap arrow. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

private theorem song_threshold (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ w > 0, ∀ {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C]
      {m : Motion I C} {L δ : ℝ} {A},
      Play m L δ A → ∀ {d t : A.End}, m.shear _ d ≤ w → m.shear _ t ≤ w →
      ∀ k < n, m.shear _ (song d t k) ≤ ε := by
  induction n generalizing ε with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨a,p,q⟩ := attenuate he 200000
    obtain ⟨w,s,tune⟩ := ih p
    refine ⟨min w a,lt_min s p, ?_⟩
    intro I C _ _ _ _ _ m L δ A z d t hd ht k hk
    obtain ⟨d1,d2⟩ := le_min_iff.mp hd
    obtain ⟨t1,t2⟩ := le_min_iff.mp ht
    cases k with
    | zero => exact (z.pay t2 (z.pay d2 t2)).trans (by linarith only [q,p])
    | succ k =>
      have prev := tune z d1 t1 k (Nat.lt_of_succ_lt_succ hk)
      exact (z.pay t2 (z.pay d2 (z.pay t2 (z.pay d2 prev)))).trans (by linarith only [q,p])

theorem Strip.cell_sub {I : Type} {C : Ac.{0}} [Tensor C] {A : Room I C}
    {J} (s : Strip A J) (f g : s.rack.End) (r c) :
    s.cell (f-g) r c = s.cell f r c - s.cell g r c := by
  simp [cell,chain_sub,sub_chain]

theorem inverse_threshold (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ e > 0, ∃ w > 0, ∀ {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] [Flex C]
      {m : Motion I C} {δ : ℝ} {A},
      Play m L δ A → ∀ {d t : A.End}, Mixed d t e → m.shear _ d ≤ w → m.shear _ t ≤ w →
        ∃ y : A.End, m.shear _ y ≤ ε ∧ d ≫ₛ y ≫ₛ d = d := by
  obtain ⟨n,p,q⟩ := thin_enough (half_pos he) L
  obtain ⟨a,pa,qa⟩ := attenuate (half_pos he) ((n:ℝ)^2 * 16^2)
  obtain ⟨e,pe,qe⟩ := hushed (f := fun e => L * √(n * (2*e))) (half_pos pa)
    (by fun_prop) (by simp)
  obtain ⟨w,pw,tune⟩ := song_threshold n (half_pos pa)
  refine ⟨e, pe, w, pw, ?_⟩
  intro I C _ _ _ _ _ _ m δ A z d t h hd ht
  let s := Strip.standard A (Fin n)
  let : Nonempty (Fin n) := ⟨⟨0,p⟩⟩
  obtain ⟨y,f,h1,h2,h3,h4⟩ := h.toeplitz pe.le p s
  refine ⟨y, ?_, h1⟩
  let low := s.matrix fun r c =>
    if c = r then s.cell f r c - y else if c < r then s.cell f r c else 0
  have cheap : ∀ r c, m.shear _ (s.cell low r c) ≤ a := by
    intro r c
    unfold low
    rw [s.cell_matrix]
    split
    · subst c
      exact (z.support (by positivity) (h3 r)).trans (qe.trans (half_le_self pa.le))
    split
    · rename_i l
      obtain ⟨k,p',g⟩ := h4 c r l
      exact (z.perturb _ _ (tune z hd ht k p') ((z.support (by positivity) g).trans qe)).trans_eq
        (add_halves _)
    · exact le_trans (le_of_eq z.zero) pa.le
  have bound := z.assemble s low cheap
  rw [Nat.card_fin] at bound
  have du : ∀ c, s.cell (f-low) c c = y := by simp [s.cell_sub,low]
  have lu : ∀ c r, c < r → s.cell (f-low) r c = 0 := by
    intro c r l
    simp [s.cell_sub,low,l.ne,l]
  exact (z.upper s du lu).trans (((z.rack s).sub ..).trans
    ((add_le_add (((z.rack s).support (by positivity) h2).trans q) (bound.trans qa)).trans_eq
      (add_halves _)))

/-- Cheap arrows get cheap inner inverses after boosting. -/
theorem inner [HasMixer] (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ w > 0, ∀ {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] [Flex C]
      {m : Motion I C} {δ : ℝ} {A},
      Play m L δ A → δ ≤ w → ∀ {d : A.End}, m.shear _ d ≤ w →
        ∃ (W B : Room I C) (p : Plug A W B), W.Pos ∧
          ∃ y : B.End, m.shear _ y ≤ ε ∧
            p.patch p d ≫ₛ y ≫ₛ p.patch p d = p.patch p d := by
  obtain ⟨e,pe,a,pa,h⟩ := inverse_threshold L he
  obtain ⟨N,tune⟩ := HasMixer.mix e pe
  obtain ⟨w,pw,q⟩ := attenuate pa (N * 16)
  refine ⟨min w a, lt_min pw pa, ?_⟩
  intro I C _ _ _ _ _ _ m δ A z l d hd
  obtain ⟨b,t,pos,r,mix⟩ := tune A d z.pos
  have u := z.patch (plug b) pos
  refine ⟨_,_,plug b,pos,h u (t := t) mix ?_ ?_⟩
  · rw [z.patch_shear _ pos]
    exact (le_min_iff.mp hd).2
  · rw [mul_assoc] at q
    exact (u.rect_cost r).trans ((show _ ≤ _ * (16 * w) by
      gcongr; exact (le_min_iff.mp l).1).trans q)

end OAI.NumberTheory.Langlands.Recording.Console
