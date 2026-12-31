module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Pier
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core.Hide
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.View.Lane

/-!
# Redeeming receipts on an open Pier

Using coarse labels controlling first digits and all fine labels
controlling the full word precision. Each available receipt
then produces an entry in the library.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open ArithmeticGeometry.Langlands

open Sight Whirl

variable {p : ℕ} [Fact p.Prime]

structure Core.OfKey (c : Core p) (K₀ K : GField) (b : ℕ) : Prop where
  first {h g} : K₀.proj h = K₀.proj g → c.Aligned h g
  all {h q} : Match K h q → Word.mk b (c.coeff h) = Word.mk b (c.trace q)

private def netImp {C : Ac} [Abel C] [Measured C] {x : C} {I K : Type}
    {L : Layout x I} {M : Layout x K} {ε : ℝ} {R R' : I → K → Prop}
    (N : Net L M ε R) (h : ∀ i j, R i j → R' i j) :
    Net L M ε R' := {N with edge := fun e => h _ _ (N.edge e)}

variable [EN.Env] {K₀ K : GField} {ε L D δ : ℝ} {s : Stage}

namespace Pier.Wings

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {rate : ℝ} {R : Pier p Ω rate K₀ K ε}
  {m z : ℕ} {a : K₀.G} {P : Nat.Primes → Prop}

theorem fit (M : R.Wings L m z a P) (g : Gp p) (w : PosReal) (hw : tiny p z ≤ w.val) :
    R.lens.Fit (M.line.shift 0 (sail K g)) w ε :=
  (M.lane g w).fit (by rw [(R.panel w).len_X]; exact zero_lt_one) (by
    rw [(R.panel w).len_X, one_mul]; exact M.defect g w hw)

def motion (M : R.Wings L s.m s.m a P) (h : R.Open L D δ s.m) (hb : s.b ≤ s.m ^ 2)
    (W : Wind p s R.W) : Motion p s ε R.cabinet.sys where
  b_le := hb
  W := R.W
  w := W.w
  v := W.v
  n := W.n
  n_ge := W.n_ge
  W_eq := W.W_eq
  w_eq := W.w_eq
  S := R.S
  G := K.G
  H := R.H
  ρ := sail K
  lens := R.lens
  markers := M.batch
  total := M.total
  label := M.label
  line := M.line
  clear _ hq := h.permit.clear hq h.group
  mobile _ hq j := h.permit.mobile W hq _ (M.ordered j) (M.left j)
  fit_W g := M.fit g _ (tiny_le.trans R.ge)
  fit_w g := M.fit g _ (W.v_tiny.trans W.v_le)
  fit_v g := M.fit g _ W.v_tiny

end Pier.Wings

omit [EN.Env] in
theorem Slip.cost_eq {K : Type} [NontriviallyNormedField K]
    [LocalFld K] [IsUltrametricDist K] {b k l : ℕ}
    (x : Slip K b k) (y : Slip K b l)
    {u v : integers K} (h : Word.mk b u = Word.mk b v) :
    x.cost y u = x.cost y v := by
  unfold cost carries
  rw [h]

namespace Core

variable (c : Core p) [NormedAlgebra ℚ_[p] c.K] (C : Crate p c.K)

theorem redeem (hp : HasPier p K₀ K ε L D δ s.m) (d : c.Clear)
    (hb : s.b ≤ s.m ^ 2) (hd : s.kx + d.d ≤ s.b)
    (key : c.OfKey K₀ K s.b) (r : c.Receipt s ε D δ) :
    Library (c.house C) s ε := by
  intro J i
  change c.Index at i
  obtain ⟨R, h⟩ := hp ((c.house C).Tape s J) (s.rate p) (s.rate_pos p)
  obtain ⟨W⟩ := h.permit.wind R.ge
  let lo (j : c.Index) := K₀.proj (c.bar i)⁻¹ * K₀.proj (c.bar j)⁻¹
  let hi (j : c.Index) := K₀.proj (c.bar i)⁻¹ * K₀.proj (c.bar j)
  obtain ⟨M⟩ := h.wings le_rfl (Nat.le_self_pow (by decide) _) 1 _ r.main
  let F j := (h.wings r.a_le r.a_large (hi j) _ r.helper).some
  have lnear j x : c.Aligned (c.bar i * R.label (lo j) x)⁻¹ (c.bar j) :=
    key.first (by rw [map_inv, map_mul, R.coarse]; simp [lo])
  have hnear j x : c.Aligned (c.bar i * ((F j).label x)) (c.bar j) :=
    key.first (by rw [map_mul, (F j).coarse]; simp [hi])
  let m := M.motion h hb W
  let helpers : Helpers m (c.house C) := {
    batch j := (F j).batch
    total j := (F j).total
    line j := (F j).line.shift 0 (sail K (1 : Gp p))
    label j x := c.helper C i j _ (hnear j x) }
  let scene (w : PosReal) (hw : tiny p r.a ≤ w.val) :
      Scene R.cabinet.signals m helpers w := {
    P := R.panel w
    sparse := R.sparse w
    view := R.view w
    fit j := (F j).fit 1 w hw
    helper j := (F j).high 1 w
    defect j := (F j).defect 1 w hw
    lane j := (F j).lane 1 w }
  refine ⟨⟨R.cabinet, {
    skins := c.hide C d hd r
    m := m
    h := helpers
    scene := scene R.W (tiny_le.trans R.ge)
    center hk := scene W.v (by rw [r.full hk]; exact W.v_tiny)
    main g := M.high g R.W
    main_defect g := M.defect g R.W (tiny_le.trans R.ge)
    main_lane g := M.lane g R.W
    lows j := R.lows (lo j)
    label j x := c.low C i j _ (lnear j x)
    low j := R.low (lo j)
    low_defect j := R.defect (lo j)
    main_net j g := netImp (M.net (lo j) g) ?_
    helper_net j k := netImp ((F k).net (lo j) 1) ?_
  }, R.jensen⟩⟩
  · rintro x y ⟨q, hq, hx⟩
    exact c.hide_main C d hd r (lnear j x)
      ((r.x.cost_eq r.y (key.all hx)).trans_le hq)
  · rintro x y ⟨q, hq, hx⟩
    rw [map_one, one_mul] at hx
    exact c.hide_helper C d hd r (lnear j x) (hnear k y)
      ((r.x.cost_eq r.x (key.all hx)).trans_le hq)

end Core

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
