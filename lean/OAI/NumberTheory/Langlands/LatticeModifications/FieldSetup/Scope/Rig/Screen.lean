module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Tine

/-!
# Finite stencil via doubling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open MGL Tags.String Gale

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} {z : S.Timbre p}
    {u : a.U z} {k : ℕ} {e : AutoSpace S.n F} {C d : ℝ}

lemma stopper (p : Nat.Primes) {h : ℝ} (hh : 0 < h) :
    ∃ d, h ≤ d ∧ d ≤ 2*h ∧ Nonempty (Stopper p d) := by
  obtain ⟨x,lo,hi⟩ := BLine.exists_norm_between (K p)
    (Real.exp_pos (-(2*h))).le (Real.exp_lt_exp.mpr (by linarith : -(2*h) < -h))
  let d := -Real.log ‖x‖
  have eq : ‖x‖ = Real.exp (-d) := by
    rw [neg_neg (Real.log ‖x‖), Real.exp_log ((Real.exp_pos _).trans lo)]
  have hd : h ≤ d := by
    rw [← neg_le_neg_iff, ← Real.exp_le_exp, ← eq]
    exact hi.le
  refine ⟨d,hd,?_, ⟨hh.trans_le hd, ⟨x,?_⟩, eq⟩⟩
  · rw [← neg_le_neg_iff, ← Real.exp_le_exp, ← eq]
    exact lo.le
  · exact hi.le.trans (Real.exp_le_one_iff.mpr (by linarith))

private lemma center_chart (a : l.Rig) (z) : InChart (a.center z) :=
  ⟨1, .refl ..⟩

namespace Stopper

private lemma around (b : Stopper p d) (w : a.Key → WI p) (z) :
    Around d (a.center z) ((b.pipe w).y z) :=
  ⟨d,b.pos,le_rfl,b.close w z⟩

private lemma nice
    (hu : Tested u k C) (he : e ∈ levels S k)
    (b : Stopper p d) (clear : Clear (2*d) z)
    {D m ε B : ℝ}
    {book : ℕ → Set (a.Key → WI p)}
    (ledger : Ledger m S.digits book)
    (ep : 0 < ε) (room : ((S.digits * Nat.card a.Key : ℕ) + 1 : ℝ) * ε ≤ D)
    (bound : cap u e (a.center z) d ≤ bass u e (a.center z) + B)
    (many : 16 * (B+D) ≤ m * ε) :
    ∃ v ∈ book (S.digits * Nat.card a.Key),
      cap u e ((b.pipe v).y z) (2*d) ≤ cap u e (a.center z) d + D := by
  let c := cap u e (a.center z) d
  let P (n : ℕ) (v : a.Key → WI p) : Prop :=
    u e ((b.pipe v).y z) ≤ c + (n+1)*ε
  have init : ∃ v, P 0 v := by
    obtain ⟨x,around,cost⟩ := pick_cap (show cap u e (a.center z) d < c + ε from
      lt_add_of_pos_right c ep)
    obtain ⟨v,rfl⟩ := b.cover around.synch
    exact ⟨v,by simpa [P] using cost.le⟩
  have w : Writable m (2*d) S.digits P := by
    intro n hn v hv τ q sep qcard
    obtain ⟨r,hr,cost⟩ := b.tap hu he v τ q sep (half_pos ep)
    refine ⟨r,hr,?_⟩
    dsimp only [P] at *
    have add : ((n:ℝ)+1)*ε ≤ D :=
      (mul_le_mul_of_nonneg_right (by gcongr) ep.le).trans room
    have extra : 8 / q.card * (u e ((b.pipe v).y z) - bass u e (a.center z)) ≤ ε / 2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (ledger.pos.trans_le qcard)]
      change c ≤ _ at bound
      linarith only [hv,bound,add,many,mul_le_mul_of_nonneg_right qcard ep.le]
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [cost,extra,hv]
  obtain ⟨v,hv,w,price,fit⟩ := ledger.fit w init
  refine ⟨v,hv,?_⟩
  have hy := ((center_chart a z).congr (b.around v z)).bound k
  have edge : Around (2*d) ((b.pipe v).y z) ((b.pipe w).y z) :=
    ⟨_,by have := b.pos; positivity,le_rfl,(b.fitted clear fit).symm⟩
  exact (hu.cap_le he hy edge).trans (price.trans (add_le_add le_rfl room))

end Stopper

lemma Relabel.low_secant
    {g : AutoSpace S.n F} {x y : a.String z}
    (hu : Tested u k C) (rel : Relabel u g x k e)
    (chart : InChart y) (base : bass u e y = bass u g x)
    {s r t price : ℝ} (hp : 0 < price) (hs : 0 ≤ s) (hr : s < r) (ht : r ≤ t)
    (bound : cap u e y s ≤ bass u e y + price/4*t)
    (small : cap u e y r ≤ cap u e y s + price/4*(r-s)) :
    Low u g x k y t price := by
  have ext := hu.extrapolate rel.tier chart hs hr small ht (Synch.refl ..)
  have le : cap u e y t ≤ bass u e y + price/2*t := by
    linarith only [ext,bound,mul_nonneg hp.le hs]
  exact rel.low_of_slope hu chart base.le (by linarith) le (by linarith) le_rfl

theorem screen {E : ℕ → ℕ} {L : ℝ} (lpos : 0 < L)
    (anchor : ∀ k, ∀ {z} (u : a.U z), Tested u (E k) C →
      ∀ g ∈ levels S k, ∀ x : a.String z, x.Bounded k →
      ∀ t > 0, Low u g x (E k) (a.center z) t L)
    {price} (hp : 0 < price) (h : ℝ) (hh : 0 < h) :
    ∃ t > 0, ∃ list, Stencil a.native E C price t h (Clear (4*h)) list := by
  obtain ⟨d,lo,hi,⟨b⟩⟩ := stopper p hh
  have dp := b.pos
  let B := L*d
  have bp : 0 < B := mul_pos lpos dp
  let D := price/4*d
  have dp' : 0 < D := mul_pos (by positivity) dp
  let n := S.digits * Nat.card a.Key
  let ε := D / (n + 1)
  have ep : 0 < ε := div_pos dp' (by positivity)
  have room : ((n:ℝ) + 1) * ε ≤ D := le_of_eq (mul_div_cancel₀ _ (by positivity))
  let m := (16 * (B+D)) / ε
  have mp : 0 < m := div_pos (by positivity) ep
  have many : 16 * (B+D) ≤ m * ε := (div_mul_cancel₀ _ ep.ne').ge
  obtain ⟨book,ledger,finite⟩ := finite_book p a.Key mp S.digits
  obtain ⟨t,ht,cash⟩ : ∃ t, 2*d ≤ t ∧ B ≤ price/4*t :=
    ⟨_, le_max_left _ (B / (price/4)), (div_le_iff₀' (by positivity)).mp (le_max_right ..)⟩

  refine ⟨t, by linarith, b.pipe '' book n, (finite n).image _, ?_, ?_⟩
  · rintro z _ _ ⟨v,_,rfl⟩
    exact (b.close _ _).mono lo
  · intro z hz k u hu g hg x hx
    change Tested u (E k) C at hu
    obtain ⟨e,rel,bd⟩ := (anchor _ u hu g hg x hx d dp).cap
      hu (center_chart ..) dp le_rfl
    rw [← rel.bass_eq] at bd
    have clear : Clear (2*d) z :=
      TagSynch.mono hz (by linarith)
    obtain ⟨v,hv,slope⟩ := b.nice hu rel.tier clear ledger ep room bd many
    have around := b.around v z
    refine ⟨_, ⟨v,hv,rfl⟩, rel.low_secant hu ((center_chart ..).congr around)
      (around.bass_eq.symm.trans rel.bass_eq) hp dp.le (by linarith) ht ?_ ?_⟩
    · rw [← around.cap_eq, ← around.bass_eq]
      exact bd.trans (add_le_add le_rfl cash)
    · rw [← around.cap_eq,show 2*d-d=d by ring]
      exact slope

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
