module

public import OAI.NumberTheory.Langlands.RankedDegree
public import OAI.NumberTheory.Langlands.PairInd
public import OAI.NumberTheory.Langlands.ScoreRealize

/-!
# From interval ceilings to score majorants
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

open Set

/-- Patch any interval from intervals of width ≤ η. -/
theorem patch (P : ℝ → ℝ → Prop) {η : ℝ} (hη : 0 < η)
    (hloc : ∀ a b, a ≤ b → b ≤ a + η → P a b)
    (hcat : ∀ a b c, a ≤ b → b ≤ c → P a b → P b c → P a c)
    (a b : ℝ) (hab : a ≤ b) : P a b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / η)
  rw [div_lt_iff₀ hη] at hn
  induction n generalizing a with
  | zero => simp only [Nat.cast_zero, zero_mul] at hn; linarith
  | succ n ih =>
    by_cases h : b ≤ a + η
    · exact hloc a b hab h
    push Not at h
    have ha : a ≤ a + η := le_add_of_nonneg_right hη.le
    refine hcat _ _ _ ha h.le (hloc _ _ ha le_rfl) (ih _ h.le ?_)
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    linarith

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]

/-- A concatenable interval property may be tested with all display
widths small. -/
theorem chop {I : Type*} (z : I → Ω → ℝ)
    (event : ∀ i a, UpperEvent {ω | a ≤ z i ω})
    {M η : ℝ} (hb : ∀ i ω, |z i ω| ≤ M) (hη : 0 < η)
    (P : Set Ω → Set Ω → Prop)
    (cat : ∀ A B C, UpperEvent A → UpperEvent B → UpperEvent C →
      A ⊆ B → B ⊆ C → P A B → P B C → P A C)
    (s : Finset I)
    (loc : ∀ A B, UpperEvent A → UpperEvent B → A ⊆ B →
      (∀ i ∈ s, ∀ x ∈ B \ A, ∀ y ∈ B \ A, z i x ≤ z i y + η) → P A B)
    (A B : Set Ω) (hA : UpperEvent A) (hB : UpperEvent B) (hab : A ⊆ B) : P A B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact loc _ _ hA hB hab (by simp)
  | @insert i s _ ih =>
    apply ih
    suffices ∀ a b : ℝ, a ≤ b → ∀ A B, UpperEvent A → UpperEvent B → A ⊆ B →
        (∀ j ∈ s, ∀ x ∈ B \ A, ∀ y ∈ B \ A, z j x ≤ z j y + η) →
        (∀ x ∈ B \ A, a ≤ z i x ∧ z i x ≤ b) → P A B by
      intro A B hA hB hab hw
      exact this (-|M|) |M| (by linarith [abs_nonneg M]) A B hA hB hab hw
        (fun x _ => abs_le.mp ((hb i x).trans (le_abs_self _)))

    refine patch _ hη ?_ ?_
    · intro a b _ hwidth A B hA hB hab hw hz
      refine loc A B hA hB hab ?_
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · intro x hx y hy
        linarith [(hz x hx).2, (hz y hy).1]
      · exact hw _ hj
    · intro a b c _ _ hab hbc A C hA hC hac hw hz
      let B := A ∪ (C ∩ {ω | b ≤ z i ω})
      have hB : UpperEvent B := hA.union (hC.inter (event i b))
      have l : A ⊆ B := subset_union_left
      have r : B ⊆ C := union_subset hac inter_subset_left
      have l' : B \ A ⊆ C \ A := fun _ hx => ⟨r hx.1, hx.2⟩
      have r' : C \ B ⊆ C \ A := fun _ hx => ⟨hx.1, fun h => hx.2 (l h)⟩
      refine cat _ _ _ hA hB hC l r ?_ ?_
      · refine hbc _ _ hA hB l (fun j hj x hx y hy => hw j hj x (l' hx) y (l' hy)) ?_
        intro x hx
        exact ⟨((hx.1).resolve_left hx.2).2, (hz x (l' hx)).2⟩
      · refine hab _ _ hB hC r (fun j hj x hx y hy => hw j hj x (r' hx) y (r' hy)) ?_
        intro x hx
        exact ⟨(hz x (r' hx)).1, le_of_not_ge (fun h => hx.2 (Or.inr ⟨hx.1,h⟩))⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Bounds increments from a on [a,b]. -/
def Ceiling (D : Degree L) (a b : L) (t : ℝ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → D x ≤ D a + ↑(t * (rk x - rk a))

variable {D : Degree L} {a b c : L} {t : ℝ}

/-- A ceiling above b also controls partial increments across b. -/
theorem Ceiling.cross (h : Ceiling D b c t) (hb : D b ≠ ⊥) (hbc : b ≤ c)
    (x : L) (hx : x ≤ c) :
    D x ≤ D (x ⊓ b) + ↑(t * (rk x - rk (x ⊓ b))) := by
  have e : AddLECancellable (D b) := by
    rw [← EReal.coe_toReal (D.ne_top b) hb]
    exact EReal.addLECancellable_coe _
  suffices D x + D b ≤ D (x ⊓ b) + ↑(t * (rk x - rk (x ⊓ b))) + D b from
    e.add_le_add_iff_right.mp this
  apply (D.supermod x b).trans
  have h₁ := h _ le_sup_right (sup_le hx hbc)
  apply (add_le_add_left h₁ _).trans
  rw [show rk (x ⊔ b) - rk b = rk x - rk (x ⊓ b) by
    linarith [rk_sup_add_rk_inf x b]]
  exact le_of_eq (by ac_rfl)

theorem Ceiling.mono (h : Ceiling D a b t) {u : ℝ} (hu : t ≤ u) :
    Ceiling D a b u :=
  fun x hx hxb => (h x hx hxb).trans <| add_le_add_right
    (EReal.coe_le_coe (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (rk_mono hx)))) _

theorem Ceiling.cat (hab : a ≤ b) (hbc : b ≤ c) (hb : D b ≠ ⊥)
    (h : Ceiling D a b t) (k : Ceiling D b c t) : Ceiling D a c t := by
  intro x hx hxc
  apply (k.cross hb hbc x hxc).trans
  apply (add_le_add_left (h _ (le_inf hx hab) inf_le_right) _).trans
  rw [add_assoc, ← EReal.coe_add, ← mul_add,
    show rk (x ⊓ b) - rk a + (rk x - rk (x ⊓ b)) = rk x - rk a by ring]

variable [CutOK L]

theorem pair_increment_ge {F : Score L} (hf : F.L1)
    (hab : a ≤ b) (hb : b ≤ F.ge t) :
    t * (rk b - rk a) ≤ F.pair (.ind b) - F.pair (.ind a) := by
  rw [← Score.mean_slice hf hab]
  have h : Score.constant t ≤ F.slice hab := by
    intro s
    rw [Score.ge_constant, Score.ge_slice]
    split
    · rename_i hs
      rw [RankIcc.le_def, RankIcc.val_cut]
      show b ≤ _
      exact (le_inf (hb.trans (F.ge_antitone hs)) le_rfl).trans le_sup_left
    · exact bot_le
  have e := Score.mean_monotone (Score.bounded_constant t).l2.l1 (hf.slice hab) h
  rw [Score.mean_constant, mul_comm] at e
  exact e

private theorem approx {F : Score L} (hf : F.Bounded)
    (hfnt : ∀ t, D (F.ge t) ≠ ⊥)
    (hc : ∀ t u, t < u → Ceiling D (F.ge t) ⊤ u)
    {η : ℝ} (hη : 0 < η) (x : L) :
    D x ≤ ↑(F.pair (.ind x) + 2*η*rk x) := by
  let v (a : ℝ) := x ⊓ F.ge a
  let r (y : L) := F.pair (.ind y) + 2*η*rk y
  suffices ∀ a b : ℝ, a ≤ b →
      D (v a) ≤ D (v b) + ↑(r (v a) - r (v b)) by
    obtain ⟨a,b,hlo,hhi⟩ := hf
    let c := max a (b+1)
    have la : v a = x := by
      have h := hlo a
      rw [Score.ge_constant, ite_eq_left le_rfl] at h
      exact inf_eq_left.mpr (le_top.trans h)
    have lc : v c = ⊥ := by
      have h := hhi c
      have hc : b < c := (lt_add_one b).trans_le (le_max_right ..)
      rw [Score.ge_constant, ite_eq_right hc.not_ge] at h
      exact le_bot_iff.mp (inf_le_right.trans h)
    simpa [la,lc,r] using this a c (le_max_left ..)
  refine patch _ hη ?_ ?_
  · intro a b hab hba
    have ceil := hc b (a+2*η) (by linarith)
    have e : v a ⊓ F.ge b = v b := by
      simp only [v, inf_assoc, inf_eq_right.mpr (F.ge_antitone hab)]

    have hv : v b ≤ v a := e ▸ inf_le_left
    apply (ceil.cross (hfnt _) le_top _ le_top).trans
    rw [e]
    refine add_le_add_right (EReal.coe_le_coe ?_) _
    have inc := pair_increment_ge (t := a) hf.l2.l1 hv inf_le_right
    dsimp only [r]
    linarith
  · intro a b c _ _ hab hbc
    apply hab.trans
    apply (add_le_add_left hbc _).trans
    rw [add_assoc, ← EReal.coe_add, add_comm (r (v b)-_), sub_add_sub_cancel]

theorem majorant {F : Score L} (hf : F.Bounded)
    (hfnt : ∀ t, D (F.ge t) ≠ ⊥)
    (hc : ∀ t u, t < u → Ceiling D (F.ge t) ⊤ u)
    (x : L) :
    D x ≤ ↑(F.pair (.ind x)) := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real h
  have hd := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)
  obtain ⟨η,hη,he⟩ := exists_pos_mul_lt (show 0 < r - F.pair (.ind x) from hd)
    (2 * rk x)
  have bad := EReal.coe_lt_coe_iff.mp (hr'.trans_le (approx hf hfnt hc hη x))
  linarith

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge

open Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
  {I : Type*} [Fintype I]

/-- If all increments on a grid cell are bounded by rate `∑ c i` whenever
the display `z` is bounded by `c` componentwise there, the sum display
majorizes the degree globally. -/
theorem majorant_sum (D : Degree L) (F : Score L) (hf : F.Bounded)
    (z : I → Ω → ℝ) (event : ∀ i a, UpperEvent {ω | a ≤ z i ω})
    (evt : ∀ t, UpperEvent {ω | t ≤ ∑ i, z i ω})
    {M : ℝ} (hb : ∀ i ω, |z i ω| ≤ M)
    (k : Set Ω → L)
    (univ : k Set.univ = ⊤)
    (mono : ∀ A B, UpperEvent A → UpperEvent B → A ⊆ B → k A ≤ k B)
    (fnt : ∀ A, UpperEvent A → D (k A) ≠ ⊥)
    (level : ∀ t, k {ω | t ≤ ∑ i, z i ω} = F.ge t)
    (cell : ∀ A B, UpperEvent A → UpperEvent B → A ⊆ B →
      ∀ c : I → ℝ, (∀ i ω, ω ∈ B \ A → z i ω ≤ c i) →
      Ceiling D (k A) (k B) (∑ i, c i))
    (x : L) :
    D x ≤ ↑(F.pair (.ind x)) := by
  apply majorant hf _ _ x
  · intro t
    rw [← level]
    exact fnt _ (evt _)
  intro t u htu
  rw [← level, ← univ]

  obtain ⟨η,hη,he⟩ := exists_pos_mul_lt (sub_pos.mpr htu) (Fintype.card I : ℝ)
  let P (A B : Set Ω) :=
    (∀ ω, ω ∈ B \ A → ∑ i, z i ω < t) → Ceiling D (k A) (k B) u
  refine chop z event hb hη P ?_ .univ ?_ _ _ (evt t) .univ (subset_univ _)
    (fun _ h => lt_of_not_ge h.2)
  · intro A B C hA hB hC hab hbc l r hz
    refine Ceiling.cat (mono _ _ hA hB hab) (mono _ _ hB hC hbc) (fnt _ hB) (l ?_) (r ?_)
    · exact fun ω h => hz ω ⟨hbc h.1, h.2⟩
    · exact fun ω h => hz ω ⟨h.1, fun a => h.2 (hab a)⟩
  · intro A B hA hB hab hw hz
    by_cases hempty : B ⊆ A
    · have := Subset.antisymm hab hempty
      subst B
      intro x hx hx'
      simp [le_antisymm hx' hx]
    obtain ⟨y,hy⟩ := not_subset.mp hempty
    let c (i : I) := z i y + η
    refine (cell A B hA hB hab c (fun i ω h => hw i (Finset.mem_univ _) _ h _ hy)).mono ?_
    simpa [c, Finset.sum_add_distrib] using
      show (∑ i, z i y) + Fintype.card I * η ≤ u by linarith [hz y hy]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge
