module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowRoll
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-! Rolling one bridge: comparison properties and lower credit. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Roll

open MeasureTheory Filter
open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C}
variable {Ω : Type*} {T X Y : C} {q : Ω → RankPP C}

namespace Fills

variable {R : Roll S T q} {x : S.pred (X ⊗ₒ R.W)}

theorem mono (h : R.Fills x) {y} (hle : x ≤ y) : R.Fills y :=
  top_unique (h.ge.trans (sup_le_sup_left hle _))

theorem rank (h : R.Fills x) :
    rk x = rk (R.front x) + (S.mass R.W - S.mass T) * S.mass X := by
  have e : rk (R.front x) + rk (S.map (X ◁ₐ R.ρ) ⊤ ⊔ x) =
      rk (⊤ : S.pred (X ⊗ₒ T)) + rk x := by
    simpa only [top_inf_eq, front, RankPP.rk_eq] using S.len.exchange (X ◁ₐ R.ρ) ⊤ x
  rw [h, S.rk_top, S.rk_top, S.mass_tensor, S.mass_tensor] at e
  linarith only [e]

end Fills

theorem front_pre (R : Roll S T q) (f : Mor X Y) (y) :
    R.front (S.pre (f ▷ₐ R.W) y) = S.pre (f ▷ₐ T) (R.front y) := by
  rw [front, front, ← S.pre_seq, ← S.pre_seq, wr_seq_wl, wl_seq_wr]

theorem map_le_front (R : Roll S T q) (f : Mor X Y) (x) :
    S.map (f ▷ₐ T) (R.front x) ≤ R.front (S.map (f ▷ₐ R.W) x) := by
  rw [S.map_le_iff, ← R.front_pre]
  exact S.pre_mono _ (S.map_le_iff.mp le_rfl)

variable [MeasurableSpace Ω] {μ : Measure Ω}
variable {R : Roll S T q} {u v : ∀ z, (q z).pred X} {ε δ : ℝ}

namespace Budget

variable {x y : S.pred (X ⊗ₒ R.W)}

theorem mono (h : R.Budget μ x u ε) (he : ε ≤ δ) : R.Budget μ x u δ := by
  obtain ⟨g,i,c,b⟩ := h.cover
  exact ⟨h.mem, g,i,c,b.trans he⟩

theorem change (h : R.Budget μ x u ε)
    {y : S.pred (Y ⊗ₒ R.W)} {v : ∀ z, (q z).pred Y}
    (hy : R.H.mem y)
    (c : ∀ᵐ z ∂μ, R.tax z y (v z) ≤ R.tax z x (u z)) :
    R.Budget μ y v ε := by
  obtain ⟨g,i,e,b⟩ := h.cover
  exact ⟨hy, g,i,(c.and e).mono (fun _ h => h.1.trans h.2), b⟩

private theorem add (h : R.Budget μ x u ε) (k : R.Budget μ y v δ)
    {a : S.pred (X ⊗ₒ R.W)} {b : ∀ z, (q z).pred X}
    (ha : R.H.mem a)
    (c : ∀ z, R.tax z a (b z) ≤ R.tax z x (u z) + R.tax z y (v z)) :
    R.Budget μ a b (ε + δ) := by
  obtain ⟨g,ig,cg,eg⟩ := h.cover
  obtain ⟨f,i,c',e⟩ := k.cover
  exact ⟨ha, g+f, ig.add i, (cg.and c').mono (fun z h => (c z).trans (add_le_add h.1 h.2)),
    (integral_add' ig i).le.trans (add_le_add eg e)⟩

variable (s : R.Sound)
include s

theorem sup (h : R.Budget μ x u ε) (k : R.Budget μ y v δ) :
    R.Budget μ (x ⊔ y) (fun z => u z ⊔ v z) (ε + δ) :=
  h.add k (R.H.sup h.mem k.mem) fun _ => s.sup h.mem k.mem ..

theorem inf (h : R.Budget μ x u ε) (k : R.Budget μ y v δ) :
    R.Budget μ (x ⊓ y) (fun z => u z ⊓ v z) (ε + δ) :=
  h.add k (R.H.inf h.mem k.mem) fun _ => s.inf h.mem k.mem ..

theorem map (f : Mor X Y) (h : R.Budget μ x u ε) :
    R.Budget μ (S.map (f ▷ₐ R.W) x) (fun z => (q z).map f (u z)) ε :=
  h.change (R.H.map _ h.mem) (Eventually.of_forall fun _ => s.map f h.mem ..)

theorem pre (f : Mor Y X) (h : R.Budget μ x u ε) :
    R.Budget μ (S.pre (f ▷ₐ R.W) x) (fun z => (q z).pre f (u z)) ε :=
  h.change (R.H.pre _ h.mem) (Eventually.of_forall fun _ => s.pre f h.mem ..)

end Budget

namespace Bridge

variable {a b : S.pred (X ⊗ₒ T)}

theorem mono (h : R.Bridge μ a u ε) (he : ε ≤ δ) : R.Bridge μ a u δ := by
  obtain ⟨x,d,h⟩ := h
  exact ⟨x, d.trans he, h.mono he⟩

theorem smaller (h : R.Bridge μ a u ε) (he : b ≤ a) : R.Bridge μ b u ε := by
  obtain ⟨x,d,h⟩ := h
  exact ⟨x, (gap_mono_left he _).trans d, h⟩

variable (s : R.Sound)
include s

theorem sup (h : R.Bridge μ a u ε) (k : R.Bridge μ b v δ) :
    R.Bridge μ (a ⊔ b) (fun z => u z ⊔ v z) (ε + δ) := by
  obtain ⟨x,d,h⟩ := h
  obtain ⟨y,e,k⟩ := k
  refine ⟨x ⊔ y, ?_, h.sup s k⟩
  have he : R.front x ⊔ R.front y ≤ R.front (x ⊔ y) :=
    sup_le (S.pre_mono _ le_sup_left) (S.pre_mono _ le_sup_right)
  exact (gap_anti_right he _).trans (((le_add_of_nonneg_right (gap_nonneg ..)).trans
    (gap_sup_add_gap_inf ..)).trans (add_le_add d e))

theorem inf (h : R.Bridge μ a u ε) (k : R.Bridge μ b v δ) :
    R.Bridge μ (a ⊓ b) (fun z => u z ⊓ v z) (ε + δ) := by
  obtain ⟨x,d,h⟩ := h
  obtain ⟨y,e,k⟩ := k
  refine ⟨x ⊓ y, ?_, h.inf s k⟩
  have he : R.front (x ⊓ y) = R.front x ⊓ R.front y := S.pre_inf ..
  rw [he]
  exact ((le_add_of_nonneg_left (gap_nonneg ..)).trans
    (gap_sup_add_gap_inf ..)).trans (add_le_add d e)

theorem map (f : Mor X Y) (h : R.Bridge μ a u ε) :
    R.Bridge μ (S.map (f ▷ₐ T) a) (fun z => (q z).map f (u z)) ε := by
  obtain ⟨x,d,h⟩ := h
  exact ⟨_, (gap_anti_right (R.map_le_front f x) _).trans ((S.gap_map ..).trans d), h.map s f⟩

theorem pre (f : Mor Y X) (h : R.Bridge μ a u ε) :
    R.Bridge μ (S.pre (f ▷ₐ T) a) (fun z => (q z).pre f (u z)) ε := by
  obtain ⟨x,d,h⟩ := h
  refine ⟨_, ?_, h.pre s f⟩
  rw [R.front_pre]
  exact (S.gap_pre ..).trans d

/-- Rollwise credit up to error. -/
theorem credit (h : R.Bridge μ a u ε) (hc : R.ClosedGap μ X ε)
    {r b : ℝ} (hr : 0 < r) (hl : R.Lower μ r X b ε) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ᵐ z ∂μ, g z ≤ rk (u z)) ∧
      rk a - b ≤ r * (∫ z, g z ∂μ) + (2 + 2*r)*ε := by
  obtain ⟨x,d,h⟩ := h
  obtain ⟨y,hy,ky⟩ := hc
  have hfill := hy.mono (y := x ⊔ y) le_sup_right
  have k : R.Budget μ (x ⊔ y) u (ε + ε) := by
    simpa only [sup_bot_eq] using h.sup s ky
  have d' : rk a - rk (R.front (x ⊔ y)) ≤ ε :=
    (sub_le_sub_left ((rk_mono inf_le_right).trans
      (rk_mono (show R.front x ≤ R.front (x ⊔ y) from S.pre_mono _ le_sup_left))) _).trans d
  obtain ⟨g,ig,hg,ag⟩ := hl _ k.mem
  obtain ⟨f,i,c,e⟩ := k.cover
  refine ⟨g-f, ig.sub i, ?_, ?_⟩
  · filter_upwards [hg,c] with z hz cz
    exact sub_le_iff_le_add'.mpr
      (hz.trans ((s.fee k.mem z _).trans (add_le_add_left cz _)))
  · rw [integral_sub' ig i]
    linarith only [ag, d', hfill.rank, mul_le_mul_of_nonneg_left e hr.le]

end Bridge
end OAI.NumberTheory.Langlands.FundamentalCurve.Roll
