/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.MeasureOps
public import OAI.NumberTheory.RankCircuits.Lens.StencilMass
public import OAI.NumberTheory.RankCircuits.Tally.Cone

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

open Tally
open HMeasure

theorem thin_subset {I : NSA.Obj} {S T : HFinset I} [q : SlimSupport (count T)]
    (h : S ⊆ T) : SlimSupport (count S) := by
  rw [slim_iff,supp_count] at *
  have : 0 ≤ (HFinset.card S : ℝˢ) ∧ (HFinset.card S : ℝˢ) ≤ HFinset.card T := by
    standardize with h; exact_mod_cast And.intro (Nat.zero_le _) (Finset.card_le_card h)
  trop

/-- The stencil term against two primitives. -/
@[internal] def hitTerm (s t : Slot) (p : HPrime) (F G : ℝˢ → ℝˢ) : ℝˢ :=
  hitDim s t p * ((F s.b - F s.a) / s.nu) * ((G t.b - G t.a) / t.mu)

namespace Slot

variable (s : Slot)

theorem muOn_sub (x y : ℝˢ) : s.muOn s.a y - s.muOn s.a x = s.muOn x y := by
  cash [s.muOn_add s.a x y]

theorem nuOn_sub (x y : ℝˢ) : s.nuOn s.a y - s.nuOn s.a x = s.nuOn x y := by
  cash [s.nuOn_add s.a x y]

theorem stencil_mu {E} (h : 0 ≤ E) : s.StencilMass (s.muOn s.a) s.mu E where
  rep := by apply StencilCover.packed; standardize; exact fun _ => rfl
  legalF := by legal
  mono x y c := sub_nonneg.mp (by rw [muOn_sub]; exact s.muOn_nonneg c.2.1)
  density x y c := by rw [muOn_sub]; trop [s.muOn_nonneg c.2.1]

theorem stencil_nu {E} (h : 0 ≤ E) : s.StencilMass (s.nuOn s.a) s.nu E where
  rep := by apply StencilCover.packed; standardize; exact fun _ => rfl
  legalF := by legal
  mono x y c := sub_nonneg.mp (by rw [nuOn_sub]; exact s.nuOn_nonneg c.2.1)
  density x y c := by rw [nuOn_sub]; trop [s.muOn_nonneg c.2.1,c.ratio,s.nuOn_nonneg c.2.1,s.b_le,s.nu_bounds]


end Slot

namespace HitSide
variable (n : HitSide) (L H : Slot)

theorem low_cell {l r} (c : (n.wide L H).Cell l r) :
    L.Cell (n.pick L.a l) (n.pick L.b r) := by
  cases n
  · exact L.full
  · exact c

theorem high_cell {l r} (c : (n.wide L H).Cell l r) :
    H.Cell (n.pick l H.a) (n.pick r H.b) := by
  cases n
  · exact c
  · exact H.full

@[internal] def term (F G : ℝˢ → ℝˢ) (p : HPrime) :=
  hitTerm (n.low L H p) (n.high L H p) p F G

theorem term_low (F : ℝˢ → ℝˢ) (p : HPrime) :
    n.term L H F (H.muOn H.a) p =
      n.dim L H p * ((F (n.low L H p).b - F (n.low L H p).a) / (n.low L H p).nu) := by
  rw [term,hitTerm,H.muOn_sub,(n.high_sub ..).muOn,div_self (Slot.mu_pos _).ne',mul_one,dim]

theorem term_high (G : ℝˢ → ℝˢ) (p : HPrime) :
    n.term L H (L.nuOn L.a) G p =
      n.dim L H p * ((G (n.high L H p).b - G (n.high L H p).a) / (n.high L H p).mu) := by
  rw [term,hitTerm,L.nuOn_sub,(n.low_sub ..).nuOn,div_self (Slot.nu_pos _).ne',mul_one,dim]

theorem term_dim : n.term L H (L.nuOn L.a) (H.muOn H.a) = n.dim L H := by
  funext p
  rw [term_low,L.nuOn_sub,(n.low_sub ..).nuOn,div_self (Slot.nu_pos _).ne',mul_one]

variable {n L H}

theorem Eligible.term {p} (e : n.Eligible L H p) (F G : ℝˢ → ℝˢ) :
    n.term L H F G p * (n.nar L H).ell =
      hitWeight p *
      (F (n.low L H p).b - F (n.low L H p).a) *
      (G (n.high L H p).b - G (n.high L H p).a) := by
  rw [HitSide.term,hitTerm,e.align.dim_wt,hitVolume,e.high_ell,hitWeight]
  have a := (n.low L H p).nu_pos
  have b := (n.high L H p).mu_pos
  have d := (n.nar L H).ell_pos
  field_simp

namespace Stencil

private theorem product_error {u v a b x y δ E : ℝˢ} (d : 0 < δ)
    (wide : v - δ*b ≼ y*δ*E) (nar : a ≼ x) (eq : u*δ = a*v) :
    u - a*b ≼ x*y*E := by
  have id : (u - a*b)*δ = a*(v - δ*b) := by cash
  trop


variable {S : HFinset hPrimes} [SlimSupport (count S)] (st : n.Stencil L H S)
include st

/-- Product stencil. -/
theorem product {F G : ℝˢ → ℝˢ} {x y : ℝˢ}
    (m : L.StencilMass F x (n.error L H)) (k : H.StencilMass G y (n.error L H))
    {l r} (c : (n.wide L H).Cell l r) :
    hsumOn (n.inside L H S l r) (n.term L H F G) -
      (F (n.pick L.b r) - F (n.pick L.a l)) *
      (G (n.pick r H.b) - G (n.pick l H.a))
    ≼ x*y*n.error L H := by
  have : SlimSupport (count (n.inside L H S l r)) :=
    thin_subset (T:=S) fun _ h => (mem_inside.mp h).1
  have lf : Legal F := m.legalF
  have lg : Legal G := k.legalF
  cases n
  · simp only [pick_lo]
    refine product_error (Slot.ell_pos _) (st.estimate k c) (m.bound st.small L.full) ?_
    focus_sum +ae
    intro p hp
    rw [(st.hit (mem_inside.mp hp).1).term]
    simp only [lo_low,lo_tile]
    ring
  · simp only [pick_hi]
    rw [mul_comm (F r - F l), mul_comm x]
    refine product_error (Slot.ell_pos _) (st.estimate m c) (k.bound st.small H.full) ?_
    focus_sum +ae
    intro p hp
    rw [(st.hit (mem_inside.mp hp).1).term]
    simp only [hi_high,hi_tile]
    ring

/-- Volume law, restricted to any wide subinterval. -/
theorem dim_inside {l r} (c : (n.wide L H).Cell l r) :
    hsumOn (n.inside L H S l r) (n.dim L H) -
      L.nuOn (n.pick L.a l) (n.pick L.b r) * H.muOn (n.pick l H.a) (n.pick r H.b)
    ≼ hitVolume L H * n.error L H := by
  have e := (n.error_pos L H).le
  have v := st.product (L.stencil_nu e) (H.stencil_mu e) c
  rw [term_dim,L.nuOn_sub,H.muOn_sub] at v
  exact v

theorem dim_total :
    hsumOn S (n.dim L H) - hitVolume L H ≼ hitVolume L H * n.error L H := by
  have e := st.dim_inside (Slot.full _)
  rw [inside_full] at e
  cases n <;>
    simp only [pick_lo,pick_hi,lo_wide,hi_wide,L.nuOn_full,H.muOn_full] at e <;>
    exact e

theorem dim_inside_bound {l r} (c : (n.wide L H).Cell l r) :
    hsumOn (n.inside L H S l r) (n.dim L H) ≼ hitVolume L H := by
  trop [st.dim_inside c,st.small]

end Stencil


theorem Eligible.dim_weight {p : HPrime} (e : n.Eligible L H p) :
    n.dim L H p ≼ (hitVolume L H / (n.wide L H).ell) * hitWeight p ∧
    (hitVolume L H / (n.wide L H).ell) * hitWeight p ≼ n.dim L H p := by
  rw [dim,e.align.dim_wt]
  have id : (n.nar L H).ell * (n.wide L H).ell = L.ell * H.ell := by
    cases n
    · rfl
    · exact mul_comm H.ell L.ell
  trop [e.low_ell,e.high_ell,n.low_sub L H p,n.high_sub L H p,
    L.b_le,(n.low L H p).b_le,(n.low L H p).lt,L.nu_bounds,(n.low L H p).nu_bounds]

theorem Stencil.dim_across {S : HFinset hPrimes} [SlimSupport (count S)] (st : n.Stencil L H S) (q : ℝˢ) :
    hsumOn (n.across L H S q) (n.dim L H) ≼ hitVolume L H * n.error L H := by
  have : SlimSupport (count (n.across L H S q)) :=
    thin_subset (T:=S) fun _ h => (mem_across.mp h).1
  have : hsumOn (n.across L H S q) (n.dim L H)
      ≼₊ (hitVolume L H / (n.wide L H).ell) * hsumOn (n.across L H S q) hitWeight := by
    focus_sum +ae
    intro p hp
    exact ⟨(st.hit (mem_across.mp hp).1).dim_weight.1, by trop⟩
  trop [st.across_weight q]

end HitSide
end OAI.NumberTheory.RankCircuits.Square
