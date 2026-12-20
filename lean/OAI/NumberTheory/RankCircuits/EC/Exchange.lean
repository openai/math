module
public import OAI.NumberTheory.RankCircuits.EC.Read

/-!
# ψ exchange at a clean place

Move a short step between factors, get a congruence up to a field
unit. Degree-two interpolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

/-- Bounded elements congruent within radius κ. -/
structure Close (w : World) (κ : ℝ) (x y : ℂ) : Prop where
  left : w.v x ≤ 1
  right : w.v y ≤ 1
  sub : w.v (x-y) ≤ κ

namespace Close

variable {w : World} {κ} {x y z a b : ℂ}

lemma nonneg (h : Close w κ x y) : 0 ≤ κ := (w.v.nonneg _).trans h.sub

lemma refl (e : 0 ≤ κ) (h : w.v x ≤ 1) : Close w κ x x :=
  ⟨h,h,by simpa⟩

lemma cancel (h : Close w κ (x*a) (y*a)) (ha : w.v a = 1) : Close w κ x y := by
  obtain ⟨l,r,s⟩ := h
  rw [←sub_mul] at s
  simp only [map_mul,ha,mul_one] at l r s
  exact ⟨l,r,s⟩

variable [Mist.Ultra w.v]

lemma trans (h : Close w κ x y) (g : Close w κ y z) : Close w κ x z :=
  ⟨h.left,g.right,by rw [show x-z = x-y+(y-z) by ring]; mist only [h.sub,g.sub]⟩

lemma mul (h : Close w κ x y) (g : Close w κ a b) : Close w κ (x*a) (y*b) where
  left := by mist only [h.left,g.left]
  right := by mist only [h.right,g.right]
  sub := by
    rw [show x*a - y*b = x*(a-b) + (x-y)*b by ring]
    mist only [h.left,g.right,h.sub,g.sub]

lemma scale (h : Close w κ x y) (g : w.v a ≤ 1) : Close w κ (a*x) (a*y) :=
  (refl h.nonneg g).mul h

end Close

lemma Theta.Sec.factor_two {T : Theta} {z f} (hf : T.Sec 2 z f) {r} (h : f r = 0) :
    ∃ d, ∀ x, f x = d * T.psi (-r) x * T.psi (z+r) x := by
  obtain ⟨g,hg,eq⟩ := hf.divide_psi (a := -r) (by simpa)

  rw [sub_neg_eq_add] at hg
  obtain ⟨d,e⟩ := hg.factor_one
  exact ⟨d, fun x ↦ by rw [eq,e]; ring⟩

namespace Job

variable {E : Env}

def Clean (J : Job E) (w : World) : Prop := J.coin w = 1

lemma clean_fin (J : Job E) {p} (hp : p ∉ E.bad) (e : ℂ ≃+* Cp p) :
    J.Clean (.fin e) := by rw [Clean,coin,E.allow_fin,ite_eq_right hp]

namespace Clean

variable {J : Job E} {w : World} (c : J.Clean w) {P} {x y : Z}
include c

lemma coin : J.coin w = 1 := c
lemma slack : E.slack w = 1 := by mist only [c.coin]

lemma sep_grid (h : P ∈ grid J.fullN) (ne : P ≠ 0) : E.rho w P = 1 := by
  mist only [J.rho_grid w h ne,c.coin]

variable [Mist.Ultra w.v]

lemma psi (hx : pr x ∈ J.full) (hy : pr y ∈ J.full) :
    w.v (E.T.psi x y) = E.rho w (pr y + pr x) := by
  rw [E.v_psi,E.logN_level w (J.full.add_mem hy hx)]
  mist only [c.slack]

private lemma escape (X Y : Pt) :
    ∃ r, pr r ∈ J.full ∧ E.rho w (pr r + X) = 1 ∧ E.rho w (pr r + Y) = 1 := by
  -- at most one forbidden point each
  have select (P) : ∃ s : Grid J.fullN, ∀ t : Grid J.fullN, t ≠ s → E.rho w (t.val + P) = 1 := by
    by_cases h : ∀ t : Grid J.fullN, E.rho w (t.val + P) = 1
    · exact ⟨0,fun _ _ ↦ h _⟩
    push Not at h
    obtain ⟨s,hs⟩ := h
    refine ⟨s,fun t ne ↦ ?_⟩
    have sep := c.sep_grid ((grid _).sub_mem t.prop s.prop) (sub_ne_zero.mpr
      (fun e ↦ ne (Subtype.ext e)))
    rw [show t.val + P = t.val - s.val + (s.val + P) by abel]
    mist only [hs,sep]
  obtain ⟨s,hs⟩ := select X
  obtain ⟨t,ht⟩ := select Y
  classical

  obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {s,t}) (t := Finset.univ) (by
    refine lt_of_le_of_lt (Finset.card_insert_le ..) ?_
    rw [Finset.card_singleton,Finset.card_univ,Grid.card]
    exact lt_of_lt_of_le (by decide : 1+1 < 100^2) (Nat.pow_le_pow_left (J.d_large.trans J.d_le_full) _))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr
  exact ⟨r.up,E.grid_level _ r.up_mem,by rw [r.pr_up];exact hs r hr.1,
    by rw [r.pr_up];exact ht r hr.2⟩

lemma exchange {x' y'} (hx : pr x ∈ J.full) (hx' : pr x' ∈ J.full)
    (hy : pr y ∈ J.full) (hy' : pr y' ∈ J.full)
    (e : x' + y = x + y') {κ} (short : E.rho w (pr (x'-x)) ≤ κ) :
    ∃ d : J.K, w.v (J.incl d) ≤ 1 ∧ ∀ u, pr u ∈ J.full →
      Close w κ (E.T.psi x' u * E.T.psi y u)
        (J.incl d * (E.T.psi x u * E.T.psi y' u)) := by
  obtain ⟨r,hr,rx,ry⟩ := c.escape (pr x) (pr y')
  let d := J.read ((E.T.psi x' r * E.T.psi y r) / (E.T.psi x r * E.T.psi y' r))

  have dd : J.incl d = _ :=
    J.incl_read (J.S.div_mem
      (J.S.mul_mem (J.psi_mem hx' hr) (J.psi_mem hy hr))
      (J.S.mul_mem (J.psi_mem hx hr) (J.psi_mem hy' hr)))
  have unit : w.v (E.T.psi x r * E.T.psi y' r) = 1 := by
    rw [map_mul, c.psi hx hr, c.psi hy' hr,rx,ry,one_mul]
  have bd : w.v (J.incl d) ≤ 1 := by
    rw [dd,map_div₀,unit,map_mul,c.psi hx' hr,c.psi hy hr]
    mist only
  obtain ⟨a,eq⟩ :=
    ((((E.T.sec_psi x').mul (E.T.sec_psi y)).adjust (show _ = 2 by rfl) e).sub
      (((E.T.sec_psi x).mul (E.T.sec_psi y')).const_mul (J.incl d))).factor_two (r := r) (by
        rw [dd,div_mul_cancel₀ _ (by mist +canonProp only [unit]),sub_self])

  have hr' : pr (-r) ∈ J.full := by rw [map_neg]; exact J.full.neg_mem hr
  have hp : pr (x+y'+r) ∈ J.full := by
    rw [map_add,map_add]; exact J.full.add_mem (J.full.add_mem hx hy') hr
  have ba : w.v a ≤ κ := by
    have hz : pr (-x) ∈ J.full := by rw [map_neg]; exact J.full.neg_mem hx
    have q := congrArg w.v (eq (-x))

    rw [show E.T.psi x (-x) = 0 by simp, zero_mul,mul_zero,sub_zero,map_mul,map_mul,map_mul,
      c.psi hx' hz, c.psi hy hz, c.psi hr' hz, c.psi hp hz,
      show pr (-x) + pr x' = pr (x'-x) by simp only [map_sub,map_neg]; abel,
      show pr (-x) + pr (-r) = -(pr r + pr x) by simp only [map_neg]; abel,
      show pr (-x) + pr (x+y'+r) = pr r + pr y' by simp only [map_neg,map_add]; abel,
      E.rho_neg,rx,ry] at q
    mist only [q,short]
  refine ⟨d,bd,fun u hu ↦ ⟨?_,?_,?_⟩⟩
  · rw [map_mul, c.psi hx' hu,c.psi hy hu]; mist only
  · rw [map_mul,map_mul,c.psi hx hu,c.psi hy' hu]; mist only [bd]
  rw [eq,map_mul,map_mul,c.psi hr' hu,c.psi hp hu]
  mist only [ba]

omit [Mist.Ultra w.v] in
lemma buoy {P} (hp : P ∈ grid J.mainN) :
    E.rho w (P - J.b) = 1 :=
  c.sep_grid ((grid _).sub_mem (grid_mono J.main_dvd hp) J.b_full_grid)
    (sub_ne_zero.mpr fun e ↦ J.b_not_main (e ▸ main_of_grid hp))

lemma exchange_two {x' y' z} (hx : pr x ∈ J.full) (hx' : pr x' ∈ J.full)
    (hy : pr y ∈ J.full) (hy' : pr y' ∈ J.full)
    (e : x'+y' = x+y+z) {κ} (small : κ < 1)
    (sx : E.rho w (pr (x'-x)) ≤ κ) (sz : E.rho w (pr z) ≤ κ) :
    ∃ d : J.K, w.v (J.incl d) ≤ 1 ∧ ∀ u, pr u ∈ grid J.mainN →
      Close w κ (E.T.psi x' u * E.T.psi y' u)
        (J.incl d * J.incl (J.candle z u) * (E.T.psi x u * E.T.psi y u)) := by
  have sy : E.rho w (pr (y'-y)) ≤ κ := by
    rw [show y'-y = z-(x'-x) by rw [←add_sub_cancel_left (x+y) z,←e]; abel,map_sub]
    mist only [sx,sz]
  have hz : pr z ∈ J.full := by
    rw [←add_sub_cancel_left (x+y) z,←e,map_sub,map_add,map_add]
    exact J.full.sub_mem (J.full.add_mem hx' hy') (J.full.add_mem hx hy)

  have f : pr (-J.b.up) ∈ J.full := by rw [map_neg,pr_up]; exact J.full.neg_mem J.b_full
  have g : pr (x'-x-J.b.up) ∈ J.full := by
    rw [map_sub,map_sub,pr_up]; exact J.full.sub_mem (J.full.sub_mem hx' hx) J.b_full
  have h : pr (z-J.b.up) ∈ J.full := by rw [map_sub,pr_up]; exact J.full.sub_mem hz J.b_full
  obtain ⟨a,ha,ax⟩ := c.exchange hx hx' f g (by abel) sx
  obtain ⟨b,hb,by'⟩ := c.exchange hy hy' g h (by rw [←add_sub_cancel_left (x+y) z,←e]; abel) sy
  refine ⟨a*b,by rw [map_mul]; mist only [ha,hb],?_⟩
  intro u hu
  have hf := J.main_full (main_of_grid hu)
  refine Close.cancel (a := E.T.psi (-J.b.up) u * E.T.psi (x'-x-J.b.up) u) ?_ ?_
  · rw [map_mul,J.incl_candle hz hf]
    convert (ax u hf).mul (by' u hf) using 1
    · ring
    mon_eq [J.psi_guard_zero (main_of_grid hu)]
  · rw [map_mul,c.psi f hf,c.psi g hf,map_neg,map_sub, pr_up, ←sub_eq_add_neg,
      show pr u + (pr (x'-x) - J.b) = (pr u - J.b) + pr (x'-x) by abel]
    mist only [small,sx,c.buoy hu]

end Clean
end Job
end OAI.NumberTheory.RankCircuits.EC
