module

public import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Physical
import OAI.NumberTheory.Langlands.Settlement

/-!
# Uplift on a single lane

Through the *whole* lane (binary recipe), effective uplift is
negligible even relative to the nominal mesh. This is stronger than
agreement of limits. In testing if a width meets a lower threshold given
by a fixed rational, nominal and effective give the **same** answer a.e.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Venue
namespace Delta
open Supply TokensMS Finset Filter Classical

/- Code each non-step as one of three types (dust and two marks).
We can charge n! steps to it, distinctly for distinct non-steps
of that type. Proved by giving the decoder. Thus the sum of uplifts
(each bounded by a thin width) benefits from this factor n!. -/

private def decode (l : Lane) (u : Option Bool × Token) : Token × ℕ :=
  let t := u.2
  let i := t.idx / l.n.factorial
  let kind : TokenKind := match u.1 with
    | none => .dust (l.shape.onSlots {t.slot})
    | some b => .mark t.name₀ b
  (⟨t.addr, t.slot, kind, i⟩, t.idx % l.n.factorial)

private lemma divMod {i j k r : ℕ} (hi : i < k) (hj : j < r) :
    ∃ z < k * r, z / r = i ∧ z % r = j := by
  refine ⟨j + r * i, ?_, ?_, ?_⟩
  · calc
      _ < r + r * i := Nat.add_lt_add_right hj _
      _ = (i+1)*r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  · simp [Nat.add_mul_div_left _ _ (by omega : 0 < r), Nat.div_eq_of_lt hj]
  · simp [Nat.mod_eq_of_lt hj]

private lemma count {A : Tokens} {l : Lane} (a : A ⊆ l.tokens) :
    (nonsteps A).card * l.n.factorial ≤ 3 * l.tokens.card := by
  have sub : nonsteps A ×ˢ range l.n.factorial ⊆
      (univ ×ˢ l.tokens).image (decode l) := by
    rintro ⟨t, j⟩ m
    obtain ⟨mt, mj⟩ := mem_product.mp m
    obtain ⟨mt, nt⟩ := mem_filter.mp mt
    obtain ⟨b, hb, r, hr, mt⟩ := Lane.mem_tokens_iff.mp (a mt)
    rcases Lane.mem_cell_iff.mp mt with
      (⟨_, _, _, _, rfl⟩ | ⟨s, hs, i, hi, rfl⟩) | ⟨⟨s, k⟩, hc, w, i, hi, rfl⟩
    · exact (nt ⟨_, rfl⟩).elim
    · obtain ⟨k, hc⟩ := Face.mem_slots.mp hs
      obtain ⟨z, hz, zi, zj⟩ := divMod hi (mem_range.mp mj)
      refine mem_image.mpr ⟨(none, l.step b r (s, k) z), mem_product.mpr ⟨mem_univ _,
        (Lane.listed_step hb hr hc hz).mem⟩, ?_⟩
      simp [decode, Lane.step, Lane.dust, zi, zj]
    · have hi' : i < l.capacity b := by unfold Lane.capacity; omega
      obtain ⟨z, hz, zi, zj⟩ := divMod hi' (mem_range.mp mj)
      refine mem_image.mpr ⟨(some w, l.step b r (s, k) z), mem_product.mpr ⟨mem_univ _,
        (Lane.listed_step hb hr hc hz).mem⟩, ?_⟩
      simp [decode, Lane.step, Lane.mark, Token.name₀, zi, zj]
  simpa using (card_le_card sub).trans card_image_le

private lemma small {A : Tokens} {l : Lane} (a : A ⊆ l.tokens) (p : l ∈ Lane.pool l.n) :
    ∑ t ∈ nonsteps A, thin t.addr.n ≤ 3 * mesh l.n / (l.n + 1 : ℚ) := by
  rw [sum_congr rfl (g:=fun _ => thin l.n) (fun _ ht => by
    rw [(Lane.listed (a (mem_filter.mp ht).1)).n]), sum_const, nsmul_eq_mul]
  have k : (nonsteps A).card * (l.n.factorial : ℚ) ≤
      3 * ((Lane.history (l.n+1) l.n).card + 1 : ℚ) := by
    exact_mod_cast (count a).trans (Nat.mul_le_mul_left _
      (Nat.le_succ_of_le (card_le_card (Lane.history_tokens p))))
  have hf := factorial_pos l.n
  rw [thin, mesh]
  field_simp
  linarith only [k]

private lemma single {l : Lane} (p : l ∈ Lane.pool l.n) (ne : l.shape.Nonempty) :
    thin l.n ≤ 3 * mesh l.n / (l.n + 1 : ℚ) := by
  obtain ⟨c, hc⟩ := ne
  have z : 0 ≤ l.n := Nat.zero_le _
  let m := Lane.listed_dust z z (Face.slot_mem hc) (show 0 < l.capacity 0 by
    unfold Lane.capacity; omega)
  simpa [nonsteps, Lane.dust, Lane.addr, sum_filter] using small (singleton_subset_iff.mpr m.mem) p

/-- Uniform verdict on meeting all rational lower thresholds through
denominator n. The last field gives robustness for further error
upward of the nominal value, going no higher than effective plus
a mark width. -/
public structure Verdict (n : ℕ) (nom : ℚ) (eff : ℝ) (active : Prop) : Prop where
  lower : nom ≤ eff
  upper : eff ≤ nom + 3 * (mesh n : ℝ) / (n + 1)
  tiny : active → thin n ≤ 3 * mesh n / (n + 1)
  agrees (x : ℚ) : x.den ≤ n → (x ≤ eff ↔ x ≤ nom)
  buffer : active → ∀ (z : ℝ), nom ≤ z → z ≤ eff + thin n →
    ∀ (x : ℚ), x.den ≤ n → (x ≤ z ↔ x ≤ nom)

private lemma verdict {n : ℕ} (hn : 6 ≤ n) {nom : ℚ} {eff : ℝ} {active : Prop}
    (lo : nom ≤ eff) (hi : eff ≤ nom + 3 * (mesh n : ℝ) / (n + 1))
    (ti : active → thin n ≤ 3 * mesh n / (n + 1)) (w : Aligned n nom) :
    Verdict n nom eff active := by
  have mp : (0 : ℝ) < mesh n := Rat.cast_pos.mpr (mesh_pos n)
  let m := 3 * (mesh n : ℝ) / (n + 1)
  have key : m + m < mesh n := by
    have u : 6 < (n : ℝ) + 1 := by exact_mod_cast (by omega : 6 < n+1)
    rw [← add_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_left u mp]
  have flip (z : ℝ) (l : nom ≤ z) (h : z ≤ nom + m + m) (x : ℚ) (d : x.den ≤ n) :
      x ≤ z ↔ x ≤ nom := by
    refine ⟨fun e => ?_, fun b => (Rat.cast_le.mpr b).trans l⟩
    by_contra! b
    have sp : (mesh n : ℝ) ≤ x - (nom : ℝ) := by
      exact_mod_cast ((Aligned.den d).sub w).mesh_le (sub_pos.mpr b)
    linarith only [e, sp, key, h]
  refine ⟨lo, hi, ti, flip _ lo (hi.trans (le_add_of_nonneg_right (by positivity))), ?_⟩
  intro a z l h
  have t : (thin n : ℝ) ≤ m := by unfold m; exact_mod_cast ti a
  exact flip z l (h.trans (add_le_add hi t))

variable {I : Type} {U : UFrame I} {D : Deck U} {c : Supply.Card U}

/-- Every palette, every card; arbitrary subset of the lane.
Active (for a further buffer) means nonempty lane palette. -/
public theorem verdicts (v : D.Valid) (hc : c ∈ D) :
    ∀ᶠ i in U.f, ∀ A, A ⊆ (c.lane i).tokens → ∀ j : Col,
      Verdict (c.lane i).n (A.width j) (effective (D.tray i) A j) c.shape.Nonempty := by
  filter_upwards [v.pool, effective_nonsteps v, (v.growing hc).eventually (eventually_ge_atTop 6)]
    with i p e n A a j
  obtain ⟨lo, hi⟩ := e A (fun _ h => Deck.tokens_iff.mpr ⟨_, hc, Lane.listed (a h)⟩) j
  specialize p _ hc _ le_rfl
  exact verdict n lo (hi.trans (add_le_add le_rfl (by exact_mod_cast small a p)))
    (single p) (.width (fun _ h => (Lane.listed (a h)).n.le) j)

end Delta
end OAI.NumberTheory.Langlands.LatticeModifications.Venue
