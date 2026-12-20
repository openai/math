/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Kite.Charges
public import OAI.NumberTheory.RankCircuits.Flags.Move
public import OAI.NumberTheory.RankCircuits.Flags.Mesh

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

def waste (U W : V.Sub) := U.leak W / V.dim
@[legal] theorem legal_waste : Legal (@waste G _ C V) := by unfold waste; legal

namespace Kite

structure Roll (k : Kite G) (V : C.Obj) where
  I : NSA.Obj.{0}
  [small : G.Small I]
  [ne : Nonempty I]
  addr : I → k.I
  cut : I → V.Sub
  legal_addr : Legal addr
  legal_cut : Legal cut

def bank (k : Kite G) (F : k.I → V.Flag) (g : k.I → V.Aut) (H : Levy V) :=
  Scale.sum fun i => k.w i * H.cost ((g i).move (F i))

@[simp] theorem bank_shift (k : Kite G) (F : k.I → V.Flag) (g : k.I → V.Aut)
    (H : Levy V) (a ma) :
    k.bank (fun i => (F i).shift a ma) g H = k.bank F g H := by
  simp only [bank,Iso.move_shift,Levy.shift]

variable {k : Kite G}

namespace Roll
attribute [instance] small ne
attribute [legal] legal_addr legal_cut

variable (r : Roll k V)

instance : HFinite r.I := G.small_hFinite _

def put (g : k.I → V.Aut) (i) := (g (r.addr i)).image (r.cut i)
@[legal] theorem legal_put : Legal r.put := by unfold put; legal


/-- Samples the negative flag configuration F, gates g. -/
structure Sound (b T p : G.R) (F : k.I → V.Flag) (g : k.I → V.Aut) (H L : Levy V) : Prop where
  count : G.res (hcard r.I) / T ≼ₐ[b] 1
  costH (i) : H.rate (r.put g i) ≺ₐ[b] p
  costL (i) : L.rate (r.put g i) ≺ₐ[b] p
  fee : Scale.sum (fun i => H.rate (r.put g i)) / T ≤ₐ[b] k.bank F g H
  moment (q : k.I → G.R) (lq : Legal q) (mq : ∀ i, q i ≼ₐ[b] 1) (U) :
    Scale.sum (fun i => q (r.addr i) * waste U (r.cut i)) / T =ₐ[b]
      -Scale.sum (fun i => k.w i * q i * mom (F i) U)

end Roll

/-! ## Sampling -/

structure Recipe (k : Kite G) (V : C.Obj) where
  b : G.R
  T : G.R
  p : G.R
  F : k.I → V.Flag
  g : k.I → V.Aut
  H : Levy V
  L : Levy V
  lo : ℝˢ
  good : k.Good b
  legalF : Legal F
  legalG : Legal g
  low : lo ≤ 0
  bound : lo ≼ₐ[b.val] 1
  fits (i) : (F i).Within lo 0
  large : 0 < T ∧ 1 ≺ₐ[b] T
  price : 0 < p ∧ T ≺ₐ[b] p
  modH (i) : H.cost ((g i).move (F i)) ≼ₐ[b] 1
  modL (i) : L.cost ((g i).move (F i)) ≼ₐ[b] 1

namespace Recipe
variable (r : Recipe k V)
attribute [legal] legalF legalG
attribute [local trop_trigger T] large
attribute [local trop_trigger p] price

def d := (r.T/r.p).sqrt

theorem d_size : 0 < r.d ∧ r.d ≺ₐ[r.b] 1 ∧ r.T ≺ₐ[r.b] r.p * r.d := by
  unfold d
  trop [(r.T/r.p).sqrt_props]
attribute [local trop_trigger d] d_size

def cost (i) (U) :=
  r.H.rate ((r.g i).image U) + r.d * r.L.rate ((r.g i).image U)
@[legal] theorem legal_cost : Legal r.cost := by unfold cost; legal

theorem cost_nn (i U) : 0 ≤ r.cost i U :=
  add_nonneg (r.H.nn _) (mul_nonneg r.d_size.1.le (r.L.nn _))

structure Pan where
  s : Grain G
  [ne : Nonempty s.cell]
  hi : s.hi = 0
  low : G.res s.lo ≼ₐ[r.b] 1
  mass (j) : s.mass j = r.T⁻¹
  Y : k.I → V.Flag
  legalY : Legal Y
  on_grid (i) : (Y i).On s
  cheap (i) : (Y i).lift (r.cost i) ≤ₐ[r.b] k.w i * r.H.cost ((r.g i).move (r.F i))
  mom (i U) : mom (Y i) U =ₐ[r.b] k.w i * mom (r.F i) U


private theorem mom_round (s : Grain G) (X : V.Flag) (hx : X.Within s.lo s.hi)
    (pick : s.Pick) {d} (fine : s.Fine d) (t : d ≺ₐ[r.b.val] 1)
    (U) : mom (X.round pick) U =ₐ[r.b] mom X U := by
  have mono {X Y : V.Flag} (h : X ≤ Y) : mom X U ≤ mom Y U := by
    apply div_le_div_of_nonneg_right _ V.dim_nonneg
    simpa using Flag.moment_mono_slope h (bot_le (a := U))
  have shift (a ma) : mom (X.shift a ma) U = mom X U + G.res a * (U.dim / V.dim) := by
    simp only [mom,Flag.moment]
    rw [X.lift_shift _ a ma,inf_top_eq, inf_bot_eq, Sub.dim_bot]; cash
  obtain ⟨l,u⟩ := hx.round_bounds pick fine (by rtrop)
  have l' := mono l
  have u' := mono u
  rw [shift] at l' u'
  have ratio : 0 ≤ U.dim / V.dim ∧ U.dim / V.dim ≤ 1 := by
    have le : U.dim ≤ V.dim := Sub.dim_mono le_top
    constructor <;> cash only [le,U.dim_nonneg]
  rtrop only [l',u',t,ratio]

private theorem weights :
    ∃ w : k.I → ℝˢ, Legal w ∧
      ∀ i, G.Mod (w i) ∧ w i ≼ₐ[r.b.val] 1 ∧ G.res (w i) = k.w i := by
  obtain ⟨f,hf⟩ := k.legal_w.approxRes
  exact ⟨_,show Legal (ieval f) by legal, fun i => by rtrop only [hf i,r.good.w i]⟩

private theorem cell_grid {a : ℝˢ} (n : a ≤ 0) (m : a ≼ₐ[r.b.val] 1) :
    ∃ s : Grain G, Nonempty s.cell ∧ s.lo ≤ a ∧ s.hi = 0 ∧
      G.res s.lo ≼ₐ[r.b] 1 ∧ (∀ j, s.mass j = r.T⁻¹) ∧ s.Fine (r.T⁻¹).val := by
  let e := (r.T⁻¹).val
  have te : e ≺ₐ[r.b.val] 1 := by unfold e; rtrop
  have epos : 0 < e := by unfold e; rtrop
  have mI : G.Mod e⁻¹ := by unfold e; rtrop
  set d := (1-a)/e
  have p : 0 < d := by unfold d; cash
  obtain ⟨k,l,u⟩ : ∃ k : ℕˢ, d ≤ k ∧ (k : ℝˢ) ≤ d+1 := by
    generalize d = w at p ⊢
    standardize with p
    exact ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one p.le).le⟩
  unfold d at l u
  have mk : G.Mod k := by rtrop
  have bounds : 1-a ≤ k*e ∧ k*e ≤ 1-a+e := by constructor <;> cash
  let s := Grain.line G (-(k*e)) e k
  have g : s.HasMesh (-(k*e)) 0 e e := by
    rw [show (0 : ℝˢ) = -(k*e)+k*e by cash]
    exact Grain.line_mesh epos.le
  have lo : s.lo ≤ a-1 := by rw [g.lo]; cash
  have : s.lo < s.hi := by cash [g.hi]
  have ne : Nonempty s.cell := by
    rcases s.cases s.hi with h|h|⟨i,_⟩
    · exfalso; cash
    · exfalso; cash
    · exact ⟨i⟩
  refine ⟨s,ne,by cash,g.hi,?_,?_,g.fine⟩
  · rw [g.lo]; rtrop only [bounds,m,te]
  · intro j
    rw [s.mass_eq,(g.upper j).antisymm (g.lower j)]
    exact G.res_val _

private theorem cook : Nonempty r.Pan := by
  obtain ⟨w,lw,ws⟩ := r.weights
  let X := fun i => (r.F i).scale (w i) (ws i).1
  have : Legal X := by unfold X; legal
  obtain ⟨s,ne,le,hi,low,mass,fine⟩ := r.cell_grid (a := r.lo*(|k.mass.val|+1))
    (by cash [r.low]) (by rtrop only [r.bound,r.good.mass])
  have bound (i) : max (w i) 0 ≤ |k.mass.val|+1 := by
    have : k.w i ≤ k.mass :=
      Scale.single_le_sum k.legal_w (fun i => (r.good.w i).1) i
    rtrop only [this,ws i]
  have within (i) : (X i).Within s.lo s.hi :=
    ((r.fits i).scale _ (ws i).1).mono (by cash only [le,r.low,bound i]) (by cash)
  obtain ⟨v,lv,hv⟩ := Flag.grains (x:=X) (by legal)
  obtain ⟨p,lp,gp⟩ := Grain.choose_pick (fun _ => s) (fun i t => r.cost i ((X i).cut t))
    (fun i => s ∪ v i) (fun _ => Grain.subset_union_left)
    (fun i _ _ ht => congrArg _ (((hv i).mono Grain.subset_union_right).ceil ht))
  refine ⟨{ s := s, hi := hi, low := low, mass := mass
            Y := fun i => (X i).round (p i)
            legalY := by legal
            on_grid := fun i => Flag.round_on ..
            cheap := ?_
            mom := ?_ }⟩
  · intro i
    refine (AlmostLE.of_le ((within i).round_lift_le (p i) _ (gp i))).trans ?_
    unfold X
    rw [Flag.lift_scale _ _ (w i) (ws i).1, (ws i).2.2, max_eq_left (r.good.w i).1]
    apply AlmostLE.mul_left_nonneg _ (r.good.w i).1 (r.good.w i).2
    have e : (r.F i).lift (r.cost i) =
        r.H.cost ((r.g i).move (r.F i)) + r.d * r.L.cost ((r.g i).move (r.F i)) := by
      rw [Levy.cost,Levy.cost,Iso.lift_move _ _ r.H.rate, Iso.lift_move _ _ r.L.rate]
      layer t
      cash unfold [cost]
    trop only [e,r.modL i]
  · intro i U
    have h := r.mom_round s (X i) (within i) (p i) fine (by rtrop) U
    unfold X at h
    simp only [mom_scale,(ws i).2.2,max_eq_left (r.good.w i).1] at h
    exact h

namespace Pan
attribute [legal] legalY

variable {r} (p : r.Pan)

def row (i j) := (p.Y i).cut (p.s.right j)
@[legal] theorem legal_row : Legal p.row := by unfold row; legal

/-- Cell sum of a levy. -/
theorem cell_sum (i) (f : V.Sub → G.R) (e : f ⊤ = 0) (lf : Legal f := by legal) :
    Scale.sum (fun j => f (p.row i j)) / r.T = (p.Y i).lift f := by
  rw [(p.on_grid i).lift f,e,p.hi,Scale.res_zero,mul_zero,zero_mul,sub_zero,zero_add]
  focus_sum; intro j; rw [p.mass]; cash unfold [row]

theorem cell_price (i) :
    Scale.sum (fun j => r.cost i (p.row i j)) / r.T ≤ₐ[r.b]
      k.w i * r.H.cost ((r.g i).move (r.F i)) := by
  have e : r.cost i ⊤ = 0 := by
    have top : (r.g i).image ⊤ = ⊤ := (r.g i).surjective.range
    simp [cost,top]
  rw [p.cell_sum i (r.cost i) e]
  exact p.cheap i

theorem cheap_cell (i j) :
    r.cost i (p.row i j) ≼ₐ[r.b] r.T := by
  have k := Scale.single_le_sum (f := fun j => r.cost i (p.row i j))
    (by legal) (fun _ => r.cost_nn ..) j
  trop only [k,r.cost_nn i (p.row i j), p.cell_price i, r.modH i,r.good.w i]

theorem cell_H (i) :
    Scale.sum (fun j => r.H.rate ((r.g i).image (p.row i j))) / r.T ≤ₐ[r.b]
      k.w i * r.H.cost ((r.g i).move (r.F i)) := by
  refine AlmostLE.trans (AlmostLE.of_le (div_le_div_of_nonneg_right ?_ r.large.1.le))
    (p.cell_price i)
  focus_sum; intro j
  exact le_add_of_nonneg_right (mul_nonneg r.d_size.1.le (r.L.nn _))

theorem cheap_both (i j) :
    r.H.rate ((r.g i).image (p.row i j)) ≺ₐ[r.b] r.p ∧
    r.L.rate ((r.g i).image (p.row i j)) ≺ₐ[r.b] r.p := by
  have e := p.cheap_cell i j
  unfold cost at e
  trop only [e,r.H.nn ((r.g i).image (p.row i j)), r.L.nn ((r.g i).image (p.row i j))]

theorem cell_waste (i U) :
    Scale.sum (fun j => waste U (p.row i j)) / r.T =ₐ[r.b]
      -(k.w i * MW.mom (r.F i) U) := by
  rw [p.cell_sum i (waste U) (by simp [waste, Sub.leak])]
  have e : (p.Y i).lift (waste U) = - MW.mom (p.Y i) U := by
    unfold MW.mom Flag.moment
    layer t
    cash unfold [waste,Sub.leak]
  trop only [e,p.mom i U]

def roll : k.Roll V where
  I := k.I ×ᵢ p.s.cell
  ne := ⟨ipair (Classical.choice k.ne) (Classical.choice p.ne)⟩
  addr := ifst
  cut i := p.row (ifst i) (isnd i)
  legal_addr := by legal
  legal_cut := by legal


theorem roll_sum (f : k.I → V.Sub → G.R) (lf : Legal f := by legal) :
    Scale.sum (fun i => f (p.roll.addr i) (p.roll.cut i)) =
      Scale.sum fun i => Scale.sum fun j => f i (p.row i j) := by
  have e := Scale.sum_prod (f := fun i => f (ifst i) (p.row (ifst i) (isnd i))) (by legal)
  simpa [roll] using e

theorem count : G.res (hcard p.roll.I) / r.T = G.res (hcard k.I) * -G.res p.s.lo := by
  have s := p.s.sum_mass
  simp only [funext p.mass,p.hi,Scale.res_zero] at s
  tally_cash only [p.roll_sum (fun _ _ => r.T⁻¹),s]

theorem sound : p.roll.Sound r.b r.T r.p r.F r.g r.H r.L where
  count := by trop only [p.count,p.low,r.good.count]
  costH i := (p.cheap_both (ifst i) (isnd i)).1
  costL i := (p.cheap_both (ifst i) (isnd i)).2
  fee := by
    unfold Roll.put bank
    rw [p.roll_sum (fun i W => r.H.rate ((r.g i).image W))]
    have := r.good.count
    focus_sum; exact p.cell_H
  moment q lq mq U := by
    rw [p.roll_sum (fun i W => q i * waste U W)]
    have := r.good.count
    focus_sum
    intro i
    tally_trop +ring only [(p.cell_waste i U).mul_left (mq i)]

end Pan

/-- Sample cuts. -/
theorem sample : ∃ cuts : k.Roll V, cuts.Sound r.b r.T r.p r.F r.g r.H r.L :=
  let p := Classical.choice r.cook
  ⟨_,p.sound⟩

end Recipe
end Kite
end OAI.NumberTheory.RankCircuits.MW
