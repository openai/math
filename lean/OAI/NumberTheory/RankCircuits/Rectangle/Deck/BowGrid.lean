/- Changed for OAI.NumberTheory.EllipticRank: geometric layer, from Bow, Sign and Cut -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Digits
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Planes
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Drizzle
public import OAI.NumberTheory.RankCircuits.Lens.Projector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

/-- Radial arc mask pen. -/
@[internal] def bow (a b : ℝˢ) : z.Pen p := z.prune (z.fog a b)

lemma bow_sends (a b) (K : z.soil p) : (z.bow a b).Sends K K := z.prune_sends _ _

lemma prune_comm (f : z.Flag p) (r : z.Pen p) :
    z.prune f * r = r * z.prune f := by
  apply Rod.ext; intro c x
  by_cases h : c ∈ f
  · simp [z.prune_on h]
  · simp [z.prune_off h]

lemma bow_comm (a b) (r : z.Pen p) : z.bow a b * r = r * z.bow a b := z.prune_comm _ _

lemma bow_zero (a) : z.bow (p := p) a a = 0 := by
  apply Rod.ext; intro c x
  rw [bow,z.prune_off (fun h => lt_irrefl _ (z.fog_lt h)),Rod.zero_hit]

lemma bow_mono {a b c d} (l : a ≤ c) (u : d ≤ b) :
    z.bow a b * z.bow c d = z.bow (p := p) c d := by
  apply Rod.ext; intro i x
  by_cases h : i ∈ z.fog c d
  · rw [Rod.mul_hit,bow,z.prune_on (z.fog_mono l u h)]
  · simp [bow,z.prune_off h]

lemma bow_min (a b c) :
    z.bow a b * z.bow a c = z.bow (p := p) a (min b c) := by
  rcases le_total b c with h|h
  · rw [min_eq_left h,bow_comm,z.bow_mono le_rfl h]
  · rw [min_eq_right h,z.bow_mono le_rfl h]

lemma bow_sep {a b c} (ha : 0 < a) (l : a ≤ b) (u : c ≤ a*p.num) :
    z.bow (p := p) a b * z.bow b c = 0 := by
  apply Rod.ext; intro i x
  by_cases h : i ∈ z.fog b c
  · rw [Rod.mul_hit,bow,z.prune_off (z.fog_sep ha l u h),Rod.zero_hit]
  · simp [bow,z.prune_off h]

lemma bow_shift (a b) (k : ℤˢ) :
    z.bow (a * p.num ^ k) (b * p.num ^ k) = z.bow (p := p) a b := by
  unfold bow; rw [fog_shift]

variable {K L : z.soil p} {c : z.Cell p} {f : z.Flag p}

lemma density_sup (K L : z.soil p) (c) :
    z.density K (K ⊔ L) c = z.density K L c := by
  standardize
  simp [Atlas.len,len,rix_sup]

lemma density_prune_on (K L) (h : c ∈ f) :
    z.density K ((z.prune f).send L) c = z.density K L c := by
  standardize with h
  simp [Atlas.len, Atlas.send_apply,Atlas.prune,h]

lemma density_prune_off (K L) (h : c ∉ f) : z.density K ((z.prune f).send L) c = 0 := by
  standardize with h
  rw [Atlas.len, c.P.len_zero (by simp [Atlas.send_apply, Atlas.prune,h]),zero_div,zero_div]

/-- Film base. -/
@[internal] abbrev stock : z.soil p := z.raise z.earth
/-- Film end (universal). -/
@[internal] abbrev tailstock : z.soil p := z.raise (z.stroke 4 ◃ z.earth)
/-- Film end on restricted stock. -/
@[internal] abbrev rim (j : ℕˢ) : z.soil p := z.raise (z.wall j 4)
lemma raise_send {r : z.Pen p} {K L}
    (h : r.Sends z.sea z.sea) (k : r.Sends K L) : r.Sends (z.raise K) (z.raise L) :=
  (h.to le_sup_left).sup (((z.stroke 2).sends _ _ _ |>.mpr k).to le_sup_right)

end Params
end OAI.NumberTheory.RankCircuits.Square
