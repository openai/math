/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Fund
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Stencil

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

set_option synthInstance.maxSize 4096

variable (C : Cabinet)

open HX HX.Obj Tariff Stencil Tally


/-- Normalized self leakage. -/
def fee (s : Slot) (X : (C.z.X s).Flag) (x : C.Line) : C.G.R :=
  X.leak (C.listen s x) X / (C.z.X s).dim

@[legal] theorem legal_fee (s) : Legal (C.fee s) := by unfold fee; legal

theorem nn (s X x) : 0 ≤ C.fee s X x := div_nonneg (Flag.leak_nonneg ..) (dim_nonneg _)

/-- Scalars used to clear any g-priced certificate cost through r zero.
No cap assumption needed. -/
structure Rest (s : Slot) (X : (C.z.X s).Flag) (r g : Scale) : Prop where
  live : C.z.Live s
  gap : r ≤ g ∧ g ≤ C.u
  scalar (a : C.k.K) : g.Mod (logHt a / C.n) → C.fee s X (C.const a) ≤ₐ[C.G.res r.v] 0

variable {C} [PlaceAPI] {s : Slot} (l : C.z.Live s) {X : (C.z.X s).Flag} {x y : C.Line}
include l

theorem fee_one : C.fee s X 1 = 0 := by
  unfold fee; rw [listen_one l]
  change X.leak (Hom.id _) _ / _ = _
  simp

theorem fee_mul (hx : C.Soft x) (hy : C.Soft y) :
    C.fee s X (x*y) ≤ C.fee s X x + C.fee s X y := by
  unfold fee; rw [listen_mul l hx hy, add_comm, ← add_div]
  exact div_le_div_of_nonneg_right (Flag.leak_comp ..) (dim_nonneg _)


theorem steps (hx : C.Soft x) {n : ℕˢ} (m : C.u.Mod n) :
    Steps (C.listen s x) n (fun i => C.listen s (x^i)) where
  small := by trop
  ok := by legal
  zero := by rw [show x^(0:ℕˢ) = 1 by standardize; simp]; exact listen_one l
  step i h := by
    rw [show x^(i+1) = x^i * x by standardize; rw [pow_succ]]
    have : (i:ℝˢ) ≤ n := by standardize with h; exact_mod_cast h.le
    exact listen_mul l (hx.pow (by trop)) hx

theorem fee_pow (hx : C.Soft x) {i n : ℕˢ} (m : C.u.Mod n) (hi : i ≤ n) :
    C.fee s X (x^i) ≤ C.G.res n * C.fee s X x := by
  unfold fee; rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (dim_nonneg _)
  layer t; exact (steps l hx m).lost _ hi

omit l

variable {r g : Scale} {n : ℕˢ} {z : C.Line}
  {I : NSA.Obj.{0}} [HFinite I]
  {d e : I ⟶ᵢ C.Line}


/-- Growth bound with an optional second, noisy axis. -/
theorem Rest.erode (h : C.Rest s X r g)
    (cert : C.ReadsOf z d)
    (mn : r.Mod n) (mi : r.Mod (hcard I))
    (hx : C.Quiet g x) (hy : C.Quiet g y) (hz : C.Quiet g z)
    (noise : ∀ i, C.Quiet g (e i))
    (words : ∀ i, ∃ j ≤ n, d i = x^j * e i ∨ d i = x^j * (e i * y))
    {T : C.G.R} (limit : ∀ i, C.fee s X (e i) ≤ₐ[C.G.res r.v] T) :
    C.fee s X z ≤ₐ[C.G.res r.v]
      C.G.res n * C.fee s X x + 2 * C.fee s X y + 2 * C.G.res (hcard I) * T := by
  obtain ⟨gap,lo⟩ := h.gap
  have px (j : ℕˢ) (l : j ≤ n) : C.Quiet g (x^j) := by
    have : (j:ℝˢ) ≤ n := by standardize with l; exact_mod_cast l
    exact hx.pow (by trop)
  have q (i) : C.Quiet g (d i) := by
    obtain ⟨j,l,t|t⟩ := words i
    · rw [t]; exact (px j l).mul (noise i)
    · rw [t]; exact (px j l).mul ((noise i).mul hy)
  obtain ⟨a,b,ma,mb,unit,eq⟩ := cert.fund hz q (by trop)

  have m : C.u.Mod (hcard I) := by trop
  have : C.G.Small I := ⟨inferInstance, by trop⟩
  have qc (c : I ⟶ᵢ C.k.K) (mc : ∀ i, g.Mod (logHt (c i) / C.n)) (i) :
      C.Soft (C.comb c d i) := by
    rw [comb_at]; exact ((C.quiet_const (mc i)).mul (q i)).mono lo
  have jq := C.join_quiet m _ (qc a ma)
  have w (c : I ⟶ᵢ C.k.K) (mc : ∀ i, g.Mod (logHt (c i) / C.n)) :
      Words (fun i => C.listen s (x^i)) n (C.listen s y)
        (fun i => C.listen s (C.comb c e i)) (C.listen s (C.join (C.comb c d))) := by
    refine ⟨_,?_,(listen_join h.live m _ (qc c mc)).symm,fun i => ?_⟩
    · legal
    obtain ⟨j,l,t⟩ := words i
    have e' : C.Soft (C.comb c e i) := by
      rw [comb_at]; exact ((C.quiet_const (mc i)).mul (noise i)).mono lo
    refine ⟨j,l,?_⟩
    rcases t with t|t
    · left
      rw [show C.comb c d i = x^j * C.comb c e i by rw [comb_at,comb_at,t]; standardize; ac_rfl]
      exact listen_mul h.live ((px j l).mono lo) e'
    · right
      rw [show C.comb c d i = x^j * (C.comb c e i * y) by rw [comb_at,comb_at,t]; standardize; ac_rfl]

      rw [listen_mul h.live ((px j l).mono lo) (e'.mul (hy.mono lo)),listen_mul h.live e' (hy.mono lo)]
      rfl
  have num := w b mb
  rw [← eq,listen_mul h.live jq (hz.mono lo)] at num
  have inj : (C.listen s (C.join (C.comb a d))).Injective := by
    rw [← play_hom h.live jq unit]
    exact (Iso.bijective _).1
  have ineq := (steps h.live (hx.mono lo) (n:=n) (by trop)).ratio inj (w a ma) num X (by legal) (by legal)
  have budget (c : I ⟶ᵢ C.k.K) (mc : ∀ i, g.Mod (logHt (c i) / C.n)) :
      Scale.sum (fun i => X.leak (C.listen s (C.comb c e i)) X) / (C.z.X s).dim ≤ₐ[C.G.res r.v]
        C.G.res (hcard I) * T := by
    have : C.G.res (hcard I) ≼ₐ[C.G.res r.v] 1 := by rtrop
    focus_sum
    intro i
    change C.fee s X (C.comb c e i) ≤ₐ[C.G.res r.v] 1*T
    rw [comb_at]
    trop only [limit i,h.scalar _ (mc i),
      fee_mul (X:=X) h.live ((C.quiet_const (mc i)).mono lo) ((noise i).mono lo)]
  replace ineq := div_le_div_of_nonneg_right ineq (C.z.X s).dim_nonneg
  rw [add_div,add_div,add_div,mul_div_assoc,mul_div_assoc] at ineq
  unfold fee
  rw [mul_assoc]
  trop -triggers only [ineq,budget a ma,budget b mb]
