module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Bridge

/-!
# Producing annulus templates

W and E both use a lift for the active template, and a trivial section for
the anchor (no defect). The latter allows the chord length J to vary, as
required for E.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC

variable [PeriodRings] [Theory] [Theta] [PeriodRingModel] [PeriodRealization]
  {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] {b : Band p}
  (F : Frame b d) (D : Dynamics p d)

local notation "Q" => ℚ_[p]

variable [TLaws] [Divisors] (hc : Compatible (BdRPlus.ofCircle p) F D)

include hc

theorem fixed_anchor (L : ℕ) (q : ℕ → Q) (hq : Low q L) :
    ∃ P : Template p d, P.Ω = 0 ∧ P.w.slope = L ∧
      ∀ J r n N : ℕ, r+L+J = N → n ≤ N → Chord D J N n q 0 → P.Cancels F r n N := by
  let P : Template p d := {
    w := .nat L
    L := L
    q := q
    θ := T p ^ L
    Ω := 0
    low := hq
    ne := pow_ne_zero _ t_ne_zero
    eig := .T_pow L
    dvd := dvd_rfl
    eig_defect := fun _ _ => .zero }
  refine ⟨P,rfl,Grade.slope_nat _,?_⟩
  intro J r n N hN hn hR
  refine ⟨show L ≤ N by omega, hn, fun i _ k hk => ?_⟩
  have hs : (0 : Matrix d d (Plus p)).map (cutAt J i) =
      cutAt (p := p) J i 1 • rotate F D (J := J) 0 := by
    rw [Matrix.map_zero _ (map_zero _), rotate, map_zero, mul_zero, zero_mul, smul_zero]
  simpa only [P, mul_one, smul_zero] using cancel F D hc q n N 0 hR 1 0 i hs k hk r L hN

variable [Interpolation]

local notation "x" => Fintype.card (d × d)

theorem live (L : ℕ) (q : ℕ → Q) (hq : Low q L)
    {M J : ℕ} (h : M ≤ J) (R : Matrix d d (Jet D.K J)) (hne : R.map (Jet.res D.K h) ≠ 0)
    (w : Grade) (hd : J*x*w.h ≤ (x+1)*w.d) (hu : w.d < (J-(M-1))*w.h) :
    ∃ P : Template p d, P.Ω ≠ 0 ∧ P.w.slope = w.slope + L ∧
      ∀ r n N : ℕ, r+L+J = N → n ≤ N → Chord D J N n q R → P.Cancels F r n N := by
  obtain ⟨g,s,hg,hs,hge,hse,hcon⟩ :=
    lift_matrix h (rotate F D R) (rotate_res_ne F D h R hne) w hd hu
  have ht : T p ^ L ≠ 0 := pow_ne_zero _ t_ne_zero
  let P : Template p d := {
    w := w.up L
    L := L
    q := q
    θ := T p ^ L * g
    Ω := T p ^ L • s
    low := hq
    ne := mul_ne_zero ht hg
    eig := hge.up L
    dvd := dvd_mul_right _ _
    eig_defect := fun i j => (hse i j).up L }
  refine ⟨P,?_,Grade.slope_up ..,?_⟩
  · intro hz
    refine hs (Matrix.ext fun i j => ?_)
    exact (mul_eq_zero.mp (congrFun (congrFun hz i) j)).resolve_left ht
  · intro r n N hN hn hR
    exact ⟨show L ≤ N by omega, hn, fun i hi k hk =>
      cancel F D hc q n N R hR g s i (hcon i hi) k hk r L hN⟩

public theorem templatesE (ch : Chords D)
    (hs : D.Semisimple) (hf : ¬ D.Nonneg) : TemplatesE F := by
  obtain ⟨l,M,hl,hM,qa,qb,R,ha,hb,hne,h⟩ := ch.e hs hf
  obtain ⟨P,ha₁,ha₂,ha₃⟩ := fixed_anchor F D hc l qa ha
  let w : Grade := ⟨x+1,x,Nat.succ_pos _⟩
  obtain ⟨P',hb₁,hb₂,hb₃⟩ := live F D hc (l-1) qb hb le_rfl R hne w
    (by simp [w, mul_comm]) (by simp [w])
  refine ⟨l,M,w.h,hl,hM,w.pos,P,P',ha₁,hb₁,ha₂.le,?_,fun n hn he => ?_⟩
  · have sw : w.slope + 1 / w.h = 1 := by
      rw [Grade.slope, ← add_div]
      simp [w]
      positivity
    rw [hb₂, add_right_comm, sw, Nat.cast_sub hl, Nat.cast_one]
    linarith
  · exact ⟨hb₃ _ _ _ (by omega) le_rfl (h n hn he).1, fun N hN =>
      ha₃ (N-n) _ _ _ (by omega) hN.le ((h n hn he).2 N hN)⟩

open Filter in
public theorem templatesW (ch : Chords D) (hf : ¬ D.Semisimple) : TemplatesW F := by
  obtain ⟨M,C,hC,h⟩ := ch.w hf
  let k := C * (x+1) * 2
  have hpos : 0 < C * (x+1) := by positivity
  refine ⟨k, by unfold k; omega, ?_⟩
  filter_upwards [eventually_gt_atTop M] with s hs
  let n := k*s
  let v := 2*x*s
  let J := v + 2*s
  let L := n+s-J
  have hCj : C*J = n := by unfold n k J v; ring
  have hn : J ≤ n := hCj ▸ Nat.le_mul_of_pos_left _ hC
  have hm : M ≤ J := by unfold J; omega
  obtain ⟨qa,qb,R,ha,hb,hca,hcb,hne⟩ := h J (n+s) n hm (by omega) (by omega)
  obtain ⟨P,ha₁,ha₂,ha₃⟩ := fixed_anchor F D hc L qa ha
  have hd : J*x*1 ≤ (x+1)*v := by apply le_of_eq; unfold J v; ring
  have hu : v < (J-(M-1))*1 := by unfold J; omega
  obtain ⟨P',hb₁,hb₂,hb₃⟩ := live F D hc L qb hb hm R hne (.nat v) hd hu
  have hv : (v : ℝ) + L = (k-1 : ℝ)*s := by
    rw [sub_mul, one_mul, eq_sub_iff_add_eq]
    have : v + L + s = k*s := by change _ = n; omega
    exact_mod_cast this
  have hN : 0+L+J = n+s := by omega
  have hl : n ≤ n+s := by omega
  rw [Grade.slope_nat] at hb₂
  exact ⟨P,P',ha₃ J _ _ _ hN hl hca,hb₃ _ _ _ hN hl hcb,ha₁,hb₁,
    by rw [ha₂, ← hv]; exact le_add_of_nonneg_left (Nat.cast_nonneg _),
    (hb₂.trans hv).le⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
