module

public import OAI.NumberTheory.Langlands.BTBasic

/-! # Chord law and the two-depth principle -/

@[expose] public section

noncomputable section
open Filter Set Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]

/-- The graph of fees allowing inclusion in a shifted lattice is convex. -/
def Chord (q : ℝ → Λ) : Prop :=
  ∀ ⦃s t a : ℝ⦄, 0 ≤ s → 0 ≤ t → a ∈ Icc (0 : ℝ) 1 →
    ∀ ⦃x r v⦄, x ≤ shift (q s) r → x ≤ shift (q t) v →
    x ≤ shift (q ((1-a)*s+a*t)) ((1-a)*r+a*v)

variable {q : ℝ → Λ}

lemma Chord.tilt (h : Chord q) (j : ℝ) :
    Chord (fun t ↦ shift (q t) (j*t)) := by
  intro s t a hs ht ha x r v b c
  rw [shift_shift] at b c ⊢
  convert h hs ht ha b c using 2
  ring

lemma Chord.inf (h : Chord q) {d t : ℝ} (ht : 0 ≤ t) (htd : t ≤ d) :
    q 0 ⊓ q d ≤ q t := by
  rcases lt_or_eq_of_le htd with ht'|rfl
  · have hd := lt_of_le_of_lt ht ht'
    have w : t/d ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hd).mpr htd⟩
    have z := h le_rfl hd.le w (x := q 0 ⊓ q d) (r := 0) (v := 0)
      (by rw [shift_zero]; exact inf_le_left) (by rw [shift_zero]; exact inf_le_right)
    rwa [mul_zero, zero_add, div_mul_cancel₀ _ hd.ne', mul_zero, zero_add,
      shift_zero] at z
  · exact inf_le_right

private lemma exists_lag {x y : Λ} (h : ∃ c, x ≤ shift y c) (hne : ¬ x ≤ y) :
    ∃ c > 0, x ≤ shift y c ∧ ∀ {r}, x ≤ shift y r → c ≤ r := by
  have p {r} (w : x ≤ shift y r) : 0 < r :=
    lt_of_not_ge (fun hr ↦ hne (w.trans (shift_le _ hr)))
  have cl : IsClosed {r | x ≤ shift y r} := by
    simpa only [gap_eq_zero] using isClosed_eq (continuous_gap_shift x y)
      (continuous_const (y := (0:ℝ)))
  obtain ⟨a,b⟩ := cl.isLeast_csInf h ⟨0, fun _ h ↦ (p h).le⟩
  exact ⟨_, p a, a, fun h ↦ b h⟩

private lemma aside (h : Chord q) {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hb : ∃ C, q d ≤ shift (q s) C)
    {g : Λ} (hg : q d ≤ g) (he : g ≤ q d ⊔ q s) {δ : ℝ} (hδ : 0 < δ)
    (hl : g ≤ shift (q d) δ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), g ≤ shift (q ((1-a)*d+a*s)) ((1-a)*δ) := by
  obtain ⟨C,hC⟩ := hb
  have e : ∀ᶠ a in 𝓝[>] (0:ℝ), a*C < (1-a)*δ :=
    mem_nhdsWithin_of_mem_nhds <| (isOpen_lt (by fun_prop) (by fun_prop) : IsOpen {a | a*C < (1-a)*δ})
      |>.mem_nhds (by simpa using hδ)
  filter_upwards [e, Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with a ha ha'
  have eq := sup_inf_assoc_of_le (q s) hg
  rw [inf_eq_right.mpr he] at eq
  rw [eq]
  apply sup_le
  · have z := h hd hs (Ioo_subset_Icc_self ha') (r := 0) (by rw [shift_zero]) hC
    rw [mul_zero, zero_add] at z
    exact z.trans (shift_mono_right _ ha.le)
  · have z := h hd hs (Ioo_subset_Icc_self ha')
      ((inf_le_right (a := q s)).trans hl) (v := 0) (by rw [shift_zero]; exact inf_le_left)
    rwa [mul_zero, add_zero] at z

/-- If the right test endpoints are combined by a lattice sum,
intersection with the left endpoint still puts us below each
interpolated constraint (up to the nearer right endpoint). -/
lemma Chord.two_depth (h : Chord q)
    (b : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∃ c, q s ≤ shift (q t) c)
    {t d D : ℝ} (ht : 0 ≤ t) (htd : t ≤ d) (hdD : d < D) :
    q 0 ⊓ (q d ⊔ q D) ≤ q t := by
  let g := (q d ⊔ q 0) ⊓ (q d ⊔ q D)
  suffices g ≤ q d from
    (le_inf inf_le_left ((inf_le_inf_right _ le_sup_right).trans this)).trans (h.inf ht htd)
  have hd := ht.trans htd
  have hD := lt_of_le_of_lt hd hdD
  have hg : q d ≤ g := le_inf le_sup_left le_sup_left
  by_contra ne
  have bg : ∃ c, g ≤ shift (q d) c := by
    obtain ⟨c,hc⟩ := b _ _ le_rfl hd
    exact ⟨max c 0, inf_le_left.trans (sup_le
      (le_shift _ (le_max_right _ _)) (hc.trans (shift_mono_right _ (le_max_left _ _))))⟩
  obtain ⟨δ,hδ,hl,m⟩ := exists_lag bg ne
  have l := aside h hd le_rfl (b _ _ hd le_rfl) hg inf_le_left hδ hl
  have r := aside h hd hD.le (b _ _ hd hD.le) hg inf_le_right hδ hl
  have e : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨a,la,ra,ha,ha'⟩ := (l.and (r.and e)).exists
  have : 0 < 1-a := sub_pos.mpr ha'
  have w : d/D ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hD).mpr hdD.le⟩
  have bc := h (by positivity) (by positivity) w la ra
  rw [show (1-d/D)*((1-a)*d+a*0)+d/D*((1-a)*d+a*D) = d by field_simp; ring] at bc
  linarith [m bc, mul_pos ha hδ]

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
