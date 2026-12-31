module
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.Price.Torque
public import OAI.NumberTheory.Langlands.Fender
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.PriceRay
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Heart
import OAI.NumberTheory.Langlands.CuffHeart

/-! Additivity in width implies charge proportionality when fees have a common phase half-plane that can be tilted slightly. Here the width witnesses are complementary cuffs. -/

public section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

variable {C : Ac} [Abel C] {X Y Z A B D : C}


lemma cok_cok {f : Mor X Y} {g : Mor Y Z}
    {a : Mor Y A} {b : Mor Z B} {d : Mor Z D}
    (ha : ExactA f a) (hb : ExactA (f ≫ₐ g) b) (hd : ExactA g d)
    (ea : a.Epic) (eb : b.Epic) (ed : d.Epic)
    (s : g.ker ≤ f.range) :
    ∃ (p : Mor A B) (q : Mor B D), ShortExactA p q := by
  have ac : a.ker = (g ≫ₐ b).ker := by
    rw [Mor.ker_seq, ← hb.range, Mor.range_seq, Mor.pull_push, ← ha.range]
    aesop
  obtain ⟨p, hp⟩ := ea.exists_desc _ ac.le
  obtain ⟨q, hq⟩ := eb.exists_desc d (by rw [← hb.range, ← hd.range]; exact Mor.range_seq_le ..)
  refine ⟨p, q, { monic := ?_, exact := ?_, epic := ?_ }⟩
  · rw [Mor.monic_iff_ker]
    apply ea.pull_injective
    rw [Mor.pull_bot, ← Mor.ker_seq, hp, ← ac]
  · rw [ExactA.iff_range, ← ea.range_seq, hp, Mor.range_seq, hd.range, ← hq, Mor.ker_seq, eb.push_pull]
  · rw [← hq] at ed
    exact ed.of_seq

end OAI.NumberTheory.Langlands.Reservoir
end

public section
namespace OAI.NumberTheory.Langlands.Reservoir
open Filter Topology


variable {w : ℝ}

private lemma doubling (x : ℝ → ℝ) (top : x w = 0)
    (plus : ∀ a b, 0 < a → 0 < b → a+b ≤ w → x (a+b) = x a + x b)
    {c : ℝ} (bound : ∀ d, 0 < d → d ≤ w → x d ≤ c) :
    ∀ d, 0 < d → d ≤ w → x d = 0 := by
  have step (d) (hd : 0 < d) (k : d ≤ w) : ∃ e, 0 < e ∧ e ≤ w ∧ x e = 2 * x d := by
    rcases k.eq_or_lt with rfl | h
    · exact ⟨d, hd, k, by rw [top, mul_zero]⟩
    by_cases m : d+d ≤ w
    · exact ⟨_, add_pos hd hd, m, by rw [plus d d hd hd m]; ring⟩
    have s := plus (w-d) d (sub_pos.mpr h) hd (by linarith)
    have t := plus (w-d) (d+d-w) (sub_pos.mpr h) (by linarith) (by linarith)
    rw [show w-d + (d+d-w) = d by ring] at t
    rw [sub_add_cancel, top] at s
    exact ⟨d+d-w, by linarith, by linarith, by linarith⟩
  have iter (n : ℕ) : ∀ d, 0 < d → d ≤ w → 2^n * x d ≤ c := by
    induction n with
    | zero => simpa using bound
    | succ n ih =>
      intro d hd k
      obtain ⟨e, he, j, h⟩ := step d hd k
      rw [pow_succ, mul_assoc, ← h]
      exact ih e he j
  have nonpos (d) (hd : 0 < d) (k : d ≤ w) : x d ≤ 0 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / x d) (by norm_num : (1:ℝ)<2)
    exact not_lt_of_ge (iter n d hd k) ((div_lt_iff₀ h).mp hn)
  intro d hd k
  rcases k.eq_or_lt with rfl | h
  · exact top
  have s := plus (w-d) d (sub_pos.mpr h) hd (by linarith)
  rw [sub_add_cancel, top] at s
  linarith [nonpos d hd k, nonpos _ (sub_pos.mpr h) (by linarith)]

private lemma line (hw : 0 < w) (f : ℝ → ℝ)
    (plus : ∀ a b, 0 < a → 0 < b → a+b ≤ w → f (a+b) = f a + f b)
    (pos : ∀ d, 0 < d → d ≤ w → 0 ≤ f d)
    (d) (hd : 0 < d) (k : d ≤ w) : f d = (d/w) * f w := by
  symm
  apply sub_eq_zero.mp
  refine doubling (fun d => (d/w) * f w - f d) ?_ ?_ (c := f w) ?_ d hd k
  · rw [div_self hw.ne', one_mul, sub_self]
  · intro a b ha hb h
    rw [plus a b ha hb h]
    ring
  · intro d hd k
    exact (sub_le_self _ (pos d hd k)).trans
      (mul_le_of_le_one_left (pos w hw le_rfl) ((div_le_one hw).mpr k))

set_option backward.isDefEq.respectTransparency.types false in
lemma waterline {C : TriCat.{0}} (P : Price C) (hw : 0 < w) (x : ℝ → C)
    (plus : ∀ a b, 0 < a → 0 < b → a+b ≤ w → P.Z (x (a+b)) = P.Z (x a) + P.Z (x b))
    {p : ℝ} (band : ∀ᶠ r in 𝓝 p, ∀ d, 0 < d → d ≤ w → P.Ioc r (r+1) (x d))
    (d) (hd : 0 < d) (k : d ≤ w) : P.Z (x d) = (d/w) • P.Z (x w) := by
  have t : ∀ᶠ r in 𝓝 p, P.r r (x d) = turnIm r ((d/w) • P.Z (x w)) := by
    filter_upwards [band] with r h
    rw [Price.r, P.Z_iso (P.piece_iso_self (h d hd k)).some, turnIm_smul]
    refine line hw (fun d => turnIm r (P.Z (x d))) ?_ ?_ d hd k
    · intro a b ha hb s
      rw [plus a b ha hb s, turnIm_add]
    · intro e he j
      simpa only [P.sine_apply] using (P.sine r).nonneg ⟨_, h e he j⟩
  rw [← P.Z_iso (P.piece_iso_self (band.self_of_nhds d hd k)).some]
  exact P.torque t.self_of_nhds (t.mono fun _ h => h.le)

end OAI.NumberTheory.Langlands.Reservoir
end

public section
namespace OAI.NumberTheory.Langlands.Reservoir
open CategoryTheory TriCat Filter Topology

variable {C : TriCat.{0}} {P : Price C} {x : C} {p w : ℝ}


namespace Fender
open scoped Ac
variable {s : Fender x}

private theorem plus_core {x y z t : P.heart p} {f g h : Mor x x}
    {a : Mor x y} {b : Mor x z} {c : Mor x t}
    (u : Ac.CuffPair f a (g ≫ₐ h)) (v : Ac.CuffPair g b (h ≫ₐ f))
    (m : Ac.CuffPair (f ≫ₐ g) c h) :
    P.Z t.1 = P.Z y.1 + P.Z z.1 := by
  obtain ⟨_, _, seq⟩ := cok_cok u.pq m.pq v.pq u.epic m.epic v.epic (by
    rw [← v.dp.range]
    exact Mor.range_seq_le ..)
  exact P.add (P.shortExact_iff.mp seq).ext

theorem Good.plus {a b : ℝ} {y z t : C} {i : x ⟶ y} {j : x ⟶ z} {k : x ⟶ t}
    (ha : 0 < a) (hb : 0 < b) (h : a+b ≤ w)
    (u : s.Good w a i) (v : s.Good w b j) (m : s.Good w (a+b) k)
    (hx : P.Ioc p (p+1) x) :
    P.Z t = P.Z y + P.Z z := by
  obtain ⟨f, hf⟩ := s.any a ha.le
  obtain ⟨g, hg⟩ := s.any b hb.le
  have ht := sub_nonneg.mpr h
  obtain ⟨e, he⟩ := s.any _ ht
  refine plus_core (P := P) (x := ⟨x, hx⟩)
    (y := ⟨y, (u.chain ha (by linarith)).ioc hx⟩)
    (z := ⟨z, (v.chain hb (by linarith)).ioc hx⟩)
    (t := ⟨t, (m.chain (by positivity) h).ioc hx⟩)
    (a := .heart i) (b := .heart j) (c := .heart k)
    (f := .heart f) (g := .heart g) (h := .heart e) ?_ ?_ ?_
  · apply Cuts.cuffPair_iff.mp
    exact u f hf (g ≫ e) (by rw [show w-a = b+(w-(a+b)) by ring]; exact s.seq hb.le ht hg he)
  · apply Cuts.cuffPair_iff.mp
    exact v g hg (e ≫ f) (by rw [show w-b = w-(a+b)+a by ring]; exact s.seq ht ha.le he hf)
  · apply Cuts.cuffPair_iff.mp
    exact m _ (s.seq ha.le hb.le hf hg) e he

@[expose] def Wet (s : Fender x) (w : ℝ) :=
  ∀ d, 0 < d → d ≤ w → ∃ (y : C) (q : x ⟶ y), s.Good w d q

theorem Wet.charge (t : s.Wet w) (hx : ∀ᶠ r in 𝓝 p, P.Ioc r (r+1) x)
    {d} (hd : 0 < d) (k : d ≤ w) {y : C} {q : x ⟶ y} (h : s.Good w d q) :
    P.Z y = (d/w) • P.Z x := by
  have h0 := hx.self_of_nhds
  have hw := hd.trans_le k
  have hy (e : ℝ) : ∃ (y : C) (q : x ⟶ y), 0 < e → e ≤ w → s.Good w e q := by
    by_cases hh : 0 < e ∧ e ≤ w
    · obtain ⟨_, q, h⟩ := t _ hh.1 hh.2
      exact ⟨_, q, fun _ _ => h⟩
    · exact ⟨x, 𝟙 x, fun a b => (hh ⟨a, b⟩).elim⟩
  choose z f g using hy
  obtain ⟨_, hloop⟩ := s.any d hd.le
  obtain ⟨i, _⟩ := (h.cuff k hloop).iso_mate ((g _ hd k).cuff k hloop) h0
  rw [P.Z_iso i, ← (g _ hw le_rfl).full hw h0]
  refine waterline P hw z ?_ (hx.mono fun _ h e a b => ((g _ a b).chain a b).ioc h) d hd k
  intro a b ha hb k
  exact Good.plus ha hb k (g a ha (by linarith)) (g b hb (by linarith))
    (g _ (add_pos ha hb) k) h0

end Fender
end OAI.NumberTheory.Langlands.Reservoir
end
