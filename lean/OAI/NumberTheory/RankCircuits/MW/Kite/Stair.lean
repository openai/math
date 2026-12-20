/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Kite.Code

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace Dial
variable (d : Dial G)

theorem final_cell : ∃ i, d.right i = d.last := by
  have := d.pos
  standardize with this
  exact (show ∀ n, 0 < n → ∃ i : Fin n, i.succ = Fin.last n from
    fun n hn => ⟨⟨n-1,by omega⟩, Fin.ext (by simp; omega)⟩) _ this

theorem no_gap {i j} (h : d.idx i < d.idx j + 1) : d.idx i ≤ d.idx j := by
  standardize with h
  norm_cast at *
  omega

theorem cover {w} (l : 0 ≤ w) (u : w < (d.n : ℝˢ)) :
    ∃ i, d.idx (d.left i) ≤ w ∧ w < d.idx (d.right i) := by
  standardize with l u
  refine ⟨⟨⌊w⌋₊, (Nat.floor_lt l).mpr u⟩,Nat.floor_le l,?_⟩
  simpa using Nat.lt_floor_add_one w

end Dial

namespace Mill
open scoped Bounds
set_option linter.unusedSectionVars false
variable {B : Book C} {z : Mill B V}

structure Pitch (z : Mill B V) (v : G.R) where
  d : Dial G
  gap : ℝˢ
  pos : 0 < gap
  small_span : (gap * d.n) ≼ₐ[z.b.val] 1
  step : z.Step d (v * G.res gap)
  tiny : gap ≺ₐ[z.b.val] 1
  mod_v : v ≼ₐ[z.b] 1
  pos_v : 0 < v


namespace Pitch
variable {v : G.R} (p : z.Pitch v)

theorem mod : G.Mod p.gap := by rtrop only [p.tiny]
def level (j) := -(p.gap * p.d.idx j)
@[legal] theorem legal_level : Legal p.level := by unfold level; legal
theorem mod_level (j) : G.Mod (p.level j) := by
  unfold level; trop only [p.mod,p.d.mod_idx j]

@[simp] theorem level_first : p.level p.d.first = 0 := by simp [level]
theorem level_last : p.level p.d.last = -(p.gap * p.d.n) := by simp [level]
theorem level_step (i) :
    p.level (p.d.left i) - p.level (p.d.right i) = p.gap := by
  cash only [p.d.idx_step i] unfold [level]
theorem level_nonpos (j) : p.level j ≤ 0 := by
  cash only [p.pos,p.d.idx_bounds j] unfold [level]

variable (st : z.Stairs p.d (v*G.res p.gap))

def flag : V.Flag :=
  Flag.span (fun i => p.level (p.d.left i)) (fun i => st.cut (p.d.right i))
    (fun _ => p.mod_level _) (by
      obtain ⟨i,e⟩ := p.d.final_cell
      exact top_unique ((show ⊤ ≤ st.cut (p.d.right i) from by rw [e,st.last]).trans
        (Sub.le_join (fun i => st.cut (p.d.right i)) i)))

theorem cut_le {t U} : (p.flag st).cut t ≤ U ↔
    ∀ i, t ≤ p.level (p.d.left i) → st.cut (p.d.right i) ≤ U :=
  Flag.cut_span_le

theorem fits : (p.flag st).Within (p.level p.d.last) 0 where
  low {t} h := by
    obtain ⟨i,e⟩ := p.d.final_cell
    have le := h.trans (show p.level p.d.last ≤ p.level (p.d.left i) from by
      rw [← e]; cash only [p.pos,p.level_step i])
    have f := (p.cut_le st).mp le_rfl i le
    rw [e,st.last] at f
    exact top_unique f
  high {t} h := bot_unique ((p.cut_le st).mpr fun i g =>
    (not_lt_of_ge (g.trans (p.level_nonpos _)) h).elim)

theorem cut_cell {t i} (lo : p.level (p.d.right i) < t) (hi : t ≤ p.level (p.d.left i)) :
    (p.flag st).cut t = st.cut (p.d.right i) := by
  refine le_antisymm ((p.cut_le st).mpr ?_) ((p.cut_le st).mp le_rfl i hi)
  intro j g
  apply st.mono
  apply p.d.no_gap
  cash only [lo.trans_le g,p.pos,p.d.idx_step j] unfold [level]

variable [z.Good]

theorem sale :
    (p.flag st).lift z.sale =
      G.res p.gap * p.d.N * avg (fun i => z.sale (st.cut (p.d.right i))) := by
  let f := fun t => z.sale ((p.flag st).cut t) - z.sale ⊤
  have : Legal f := by unfold f; legal
  let S := fun j => lineInt (p.level j) 0 f (p.mod_level _)
  have : Legal S := by unfold S; legal
  have first : S p.d.first = 0 := by
    unfold S; layer t; rw [p.level_first]; split; · exfalso; cash
    rfl
  rw [lift_neg_window (p.fits st) (p.level_nonpos _) _ (p.mod_level _)]
  change S p.d.last = _
  rw [← sub_zero (S p.d.last), ← first, ← p.d.sum_steps S, mul_assoc,
    show p.d.N = G.res (hcard p.d.cells) by simp [Dial.N],
    ← sum_avg (fun i => z.sale (st.cut (p.d.right i)))]
  focus_sum
  intro i
  have gap := p.level_step i
  have res : G.res p.gap =
      G.res (p.level (p.d.left i)) - G.res (p.level (p.d.right i)) := by
    rtrop only [gap,p.mod_level (p.d.left i),p.mod_level (p.d.right i)]
  rw (occs := .pos [1]) [res]
  rw [← lineInt_const (ma := p.mod_level _) (mb := p.mod_level _) (by cash [p.pos])]
  unfold S; layer t
  have u := p.level_nonpos (p.d.left i)
  by_cases ht : p.level (p.d.right i) < t ∧ t ≤ p.level (p.d.left i)
  · unfold f; rw [p.cut_cell st ht.1 ht.2, sale_top]; split_ifs <;> rtrop
  split_ifs <;> rtrop [p.pos]

theorem cover {t} (lo : p.level p.d.last < t) (hi : t ≤ 0) :
    ∃ j, (p.flag st).cut t = st.cut j ∧
      v * G.res p.gap * p.d.tick j =ₐ[z.b] -(v * G.res t) := by
  rw [p.level_last] at lo
  obtain ⟨i,e,f⟩ := p.d.cover (w := -t / p.gap) (by cash [p.pos]) (by cash [p.pos])
  have l : p.level (p.d.right i) < t := by cash only [p.pos,f] unfold [level]
  have h : t ≤ p.level (p.d.left i) := by cash only [p.pos,e] unfold [level]
  refine ⟨_,p.cut_cell st l h,?_⟩
  have tlevel : t =ₐ[z.b.val] p.level (p.d.right i) := by
    trop only [l,h,p.level_step i,p.tiny]
  unfold level at tlevel
  unfold Dial.tick
  have tx : G.res t =ₐ[z.b] -(G.res p.gap * G.res (p.d.idx (p.d.right i))) := by
    calc
      _ =ₐ[z.b] G.res (-(p.gap * p.d.idx (p.d.right i))) := by
        rtrop only [tlevel,p.mod,p.d.mod_idx (p.d.right i)]
      _ = _ := by rw [Scale.res_neg,G.res_mul p.mod (p.d.mod_idx _)]
  trop +ring only [tx.mul_left p.mod_v]

theorem works :
    z.StairFlag v (p.level p.d.last) (p.flag st) where
  low := p.level_nonpos _
  small := by rw [p.level_last]; trop only [p.small_span]
  fits := p.fits st
  bill := by rw [p.sale]; trop +ring only [st.bill p.step]
  cheap lo hi := by
    obtain ⟨j,e,_⟩ := p.cover st lo hi
    rw [e]; exact st.cheap p.step j
  det lo hi U := by
    obtain ⟨j,e,tick⟩ := p.cover st lo hi
    rw [e]
    have l (W : V.Sub) : B.len W ≼ₐ[z.b] 1 := by trop only [z.len_bounds W]
    trop +ring only [(st.best j).det (p.step.mod j) U,
      tick.mul_right (l U), tick.mul_right (l (st.cut j))]

end Pitch

theorem pitch [z.Good]
    {v : G.R} (pos : 0 < v) (u : 1 ≼ₐ[z.b] v) (m : v ≼ₐ[z.b] 1)
    {a : ℝˢ} (ma : a ≼ₐ[z.b.val] 1) :
    ∃ p : z.Pitch v, p.level p.d.last ≤ a := by
  obtain ⟨S,s₀,sa,ms,cost⟩ :
      ∃ S : ℝˢ, 0 < S ∧ -S ≤ a ∧ S ≼ₐ[z.b.val] 1 ∧ z.budget ≤ v * G.res S := by
    let goal := z.budget / v
    have : goal ≼ₐ[z.b] 1 := by unfold goal; trop
    refine ⟨1+|a|+|goal.val|,by cash,by cash,by rtrop,?_⟩
    have l : goal ≤ G.res (1+|a|+|goal.val|) := by rtrop
    cash only [show z.budget/v ≤ _ from l,pos]
  obtain ⟨n,pn,lo,hi⟩ : ∃ n : ℕˢ, 0 < n ∧ z.p.val ^ 2 ≤ n ∧ (n : ℝˢ) ≤ z.p.val ^ 2 + 1 := by
    have pp : 0 < z.p.val := by rtrop only [z.p_pos]
    generalize z.p.val = t at pp ⊢
    standardize with pp
    exact ⟨_, Nat.ceil_pos.mpr (sq_pos_of_pos pp), Nat.le_ceil _,
      (Nat.ceil_lt_add_one (sq_nonneg t)).le⟩
  have nsmall : (n : ℝˢ) ≼ₐ[B.r.val] 1 := by rtrop
  have plarge : z.p.val ≺ₐ[z.b.val] (n:ℝˢ) := by rtrop

  let d : Dial G := ⟨n,pn,by rtrop⟩
  have np : (0:ℝˢ) < n := by exact_mod_cast pn
  have gap : S / n * d.n = S := div_mul_cancel₀ _ np.ne'
  have gap_tiny : S / n ≺ₐ[z.b.val] 1 := by rtrop
  have gapRes : v * G.res (S/n) * d.N = v * G.res S := by
    rw [mul_assoc, Dial.N, ← G.res_mul (by rtrop) d.mod_n, gap]
  have step : z.Step d (v * G.res (S/n)) :=
    { nn := by rtrop
      high := by rw [gapRes]; exact cost
      cap := by rw [gapRes]; rtrop only [m,ms]
      fine := by rtrop only [plarge,ms,m,(Good.p_large (z:=z))]
      small := by unfold Dial.N; change G.res (n:ℝˢ) ≼ₐ[B.r] 1; rtrop only [nsmall] }
  let pitch : z.Pitch v :=
    { d := d
      gap := S/n
      pos := div_pos s₀ np
      tiny := gap_tiny
      step := step
      mod_v := m
      pos_v := pos
      small_span := gap.symm ▸ ms }
  refine ⟨pitch, ?_⟩
  rw [pitch.level_last]
  exact (neg_le_neg gap.ge).trans sa

/-- Flag BG from a Mill encoding. -/
theorem Code.wins [z.Good] [C.FullStock] (refined : z.Refined)
    {k : Kite G} {F : k.I → V.Flag} {H E : Levy V} {bank}
    (c : z.Code k F)
    (pay : z.PaysFor H E bank)
    {a} (low : a ≤ 0) (ma : a ≼ₐ[z.b.val] 1) (fit : ∀ i, (F i).Within a 0) :
    ∃ X, k.Wins z.b F H E a 0 bank X := by
  obtain ⟨p,l⟩ := pitch c.good.pos c.good.unit c.good.bid.2 ma
  obtain ⟨stairs⟩ := z.staircase _ _ refined p.step
  have win := c.root pay (p.works stairs) (fun i => (fit i).mono l le_rfl)
  exact ⟨_, win.clamp c.good l low le_rfl fit c.legal_flags
    (ml := by rtrop only [ma]) (mr := G.mod_zero)⟩

end Mill
end OAI.NumberTheory.RankCircuits.MW
