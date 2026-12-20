module
public import OAI.NumberTheory.ShaFiniteness.Gauge.LeakLaw
public import OAI.NumberTheory.ShaFiniteness.Gauge.Widen
public import OAI.NumberTheory.ShaFiniteness.Gauge.Selector

/-!
# Layers on the first pad block and slide conditions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Gauge.Pad
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp Slot)
open Ramp Pas
variable {D : Script} {g : Gauge D} (p : g.Pad) (j : Fin p.R)

/-- Focus on pad coordinate `j`, suppressing all other coordinates. -/
def clip {s : Stamp} {ι} (b : D.S ⟶ᵢ fixed ι) (t : ι → Option Stamp)
    (h : ∀ i v, t i = some v → v.Thin s) : Layer D s (Fin p.R × ι) where
  block := ★[d := p.block](fun x => (d x, b x))
  t a := if a.1 = j then t a.2 else some s
  thin a v e := by
    split at e
    · exact h _ _ e
    · cases e; exact .refl _

variable (r : g.Ramp)

def hi := p.clip j r.bands r.thinner r.thin

theorem thin_wider (i v) (e : r.wider i = some v) : v.Thin r.slot := by
  rw [Ramp.wider,Function.comp_apply] at e
  cases h : r.thinner i with
  | none => rw [h,Fee.shorten] at e; contradiction
  | some t =>
    rw [h,Fee.shorten] at e
    split at e
    · cases e
      apply OAI.NumberTheory.RankCircuits.Square.Stamp.Thin.trans _ (r.thin _ _ h)
      exact ⟨rfl,sub_le_self _ r.delta_pos.le⟩
    · contradiction

def lo := p.clip j r.bands r.wider (thin_wider r)

theorem index_in {x} (h : p.block x = std j) :
    (p.big j).index x = hval (hpGet g.port x) := by
  unfold Gauge.index big pair
  standardize with h
  simp [Port.sub,Port.pair,Port.full,weave_val,h]

theorem index_out {x} (h : p.block x ≠ std j) :
    g.J ≤ (p.big j).index x := by
  unfold Gauge.index big pair
  standardize with h
  simp [Port.sub,Port.pair,Port.full,weave_val]
  apply le_add_left
  apply Nat.le_mul_of_pos_left
  simpa [Fin.pos_iff_ne_zero,← Equiv.eq_symm_apply] using h

theorem hi_in {x} (h : p.block x = std j) :
    (p.hi j r).level x = r.l (hpGet g.port x) := by
  unfold Layer.level hi clip depth Ramp.l Ramp.bands
  standardize with h
  simp [h]

theorem hi_out {x} (h : p.block x ≠ std j) :
    (p.hi j r).level x = r.order := by
  unfold Layer.level hi clip depth Ramp.order
  standardize with h
  simp [h]

private theorem tol :
    std (slack D) * r.order + 1 ≤ D.n * std r.delta := by
  have l : 1 ≺ (D.n : ℝˢ) := Fits.large D.S
  have hz := Ramp.slack_pos D
  have b : std (slack D) + 1 ≤ D.n * std (slack D * r.slot.t) := by
    have q : 0 < std (slack D * r.slot.t) := by standardize; exact mul_pos hz r.slot.t_pos
    trop [q]
  unfold Ramp.order Ramp.delta
  standardize with b
  unfold OAI.NumberTheory.RankCircuits.Square.Stamp.m
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
    (mul_nonneg (Nat.cast_nonneg _) r.slot.t_pos.le)).le hz.le) _)
  linarith

private theorem drop (n : ℕ) (t : Option Stamp) (d η : ℝ) (h : η + 1 ≤ n * d) :
    let a := (Fee.shorten d t).elim 0 (fun s => s.m n)
    a = 0 ∨ a + η ≤ ((t.elim 0 (fun s => s.m n) : ℕ) : ℝ) := by
  cases t with
  | none => exact Or.inl rfl
  | some s =>
    rw [Fee.shorten]
    split
    · right
      change (⌈(n:ℝ)*(s.t-d)⌉₊ : ℝ) + η ≤ (⌈(n:ℝ)*s.t⌉₊ : ℝ)
      have : 0 ≤ s.t - d := by linarith
      linarith [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) this), Nat.le_ceil ((n:ℝ)*s.t)]
    · exact Or.inl rfl

theorem lo_in {x} (h : p.block x = std j) :
    (p.lo j r).level x = 0 ∨ (p.lo j r).level x + std (slack D) * r.order ≤
      (r.l (hpGet g.port x) : ℝˢ) := by
  have b := tol r
  unfold Layer.level lo clip depth Ramp.l Ramp.bands Ramp.wider
  standardize with b h
  simp only [Function.comp_apply, h, ite_true]
  exact drop _ _ _ _ b

theorem slides (hr : r.Eligible) :
    Slides (p.big j) (p.lo j r) (p.hi j r) := by
  intro a b
  have w : (p.lo j r).level a ≤ r.order := (p.lo j r).bound _
  by_cases hb : p.block b = std j
  swap
  · rw [p.hi_out j r hb]
    exact le_add_right w
  rw [p.hi_in j r hb, p.index_in j hb]
  let x := hpGet g.port a
  let y := hpGet g.port b
  by_cases ha : p.block a = std j
  swap
  · by_cases h : g.J ≤ 2 * hval y
    · rw [hr.edge h]
      exact le_add_right w
    have m := p.index_out j ha
    have k := hr.padding
    change _ ≤ r.l y + (_ - hval y)
    standardize with h m k w
    norm_num at h k; omega
  rw [p.index_in j ha]
  change _ ≤ r.l y + (hval x - hval y)
  obtain h|h := p.lo_in j r ha
  · rw [h]; standardize; omega
  change _ ≤ (r.l x : ℝˢ) at h
  rcases le_total (hval x) (hval y) with l|l
  · apply le_add_right
    apply le_trans _ (hr.mono l)
    standardize with h
    exact_mod_cast (le_trans (le_add_of_nonneg_right (mul_nonneg (slack_pos D).le (by positivity))) h)
  · have k := hr.ramp l
    standardize with k l h
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_sub l]
    linarith

open Stage.Obj

theorem curtain (S : Square D) (s : S.menu) {ι} [Fintype ι] b (t : ι → Option Stamp) h :
    S.curtain s (p.clip j b t h) = ((S.slot s).block p.block j).map (S.web s b t) := by
  let M := p.clip j b t h
  have row (i : ι) : (S.slot s).block M.block (j,i) =
      (S.slot s).block p.block j * (S.slot s).block b i := by
    unfold BAction.block
    rw [← (S.slot s).vert_mul (Op.rat_block ..) (Op.rat_block ..)]
    congr 1
    simp only [Op.block,Op.mask_mul]
    congr 1
    unfold M clip; standardize
    funext x; simp
  have focus (i) : M.t (j,i) = t i := ite_eq_left rfl
  change S.web s M.block M.t = _
  rw [Cabinet.web,Cabinet.web,Hom.map_iSup]
  apply le_antisymm
  · apply iSup_le; rintro ⟨k,i⟩
    by_cases h : k = j
    · subst k; rw [row, focus, Hom.mul_map]
      exact le_iSup_of_le i le_rfl
    rw [show M.t (k,i) = some s.val from ite_eq_right h, S.suffix_self, Hom.map_bot]
    exact bot_le
  apply iSup_le; intro i
  apply le_iSup_of_le (j,i)
  rw [row, focus, Hom.mul_map]

end OAI.NumberTheory.ShaFiniteness.Gauge.Pad
