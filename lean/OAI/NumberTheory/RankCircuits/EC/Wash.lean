module
public import OAI.NumberTheory.RankCircuits.EC.Paint
public import OAI.NumberTheory.RankCircuits.EC.Exchange
public import OAI.NumberTheory.RankCircuits.EC.HaloDisk

/-!
# Palette wash

At a clean place, when a sheet meets another after moving label, the
two evaluations are congruent to collision depth (times label gate,
times scalar). Exchange lemma for ψ, and Lipschitz Halo for changes
of input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

private lemma beam_candle {z x u}
    (hz : pr z ∈ J.main) (hx : pr x ∈ J.main) (hu : pr u ∈ J.main) :
    E.T.beam u (x-J.b.up) z =
    J.incl (J.candle z (x+u)) / J.incl (J.candle z x) := by
  have hx' : pr (x+u) ∈ J.main := by rw [map_add]; exact J.main.add_mem hx hu
  rw [J.incl_candle (J.main_full hz) (J.main_full hx'),
    J.incl_candle (J.main_full hz) (J.main_full hx),Theta.beam]
  have e (a b) : E.T.psi (z+a) b / E.T.psi a b =
      E.T.sigma (b+(z+a)) / E.T.sigma (b+a) * phase z b := by
    rw [Theta.psi,Theta.psi,mul_div_mul_comm,phase.add_left,
      mul_div_cancel_right₀ _ (phase.ne_zero _ _)]
  simp only [sub_eq_add_neg,e]
  rw [mul_div_mul_comm (_ / _) (phase z (x+u)),phase.add_right,
    mul_div_cancel_left₀ _ (phase.ne_zero _ _),
    mul_div_right_comm _ (phase z u)]
  simp only [add_assoc,add_left_comm]

variable {J} {w : World} [Mist.Ultra w.v]

private lemma Clean.halo {n} (c : J.Clean w) (q : Grid n) {b y}
    (hb : E.rho w b = 1) (hx : E.rho w (q.val + b) = 1) (hy : E.rho w y < 1) :
    Close w (E.rho w y) (E.T.halo q b y) 1 := by
  refine ⟨(E.halo_v_disk w c.slack q hb hx hy).le,by simp,?_⟩
  have e := E.halo_difference w c.slack q hb hx hy 1 0
  rw [pow_one,Function.iterate_one,fwdDiff,zero_add,one_smul,zero_smul,
    E.T.halo_zero q (by mist only [hb]) (by mist only [hx])] at e
  exact e

lemma Clean.quote_le (c : J.Clean w) {n t x} (h : J.Quote n t x) : w.v x ≤ 1 := by
  have e := h.bound w
  rw [c.coin,one_pow,mul_one] at e
  mist only [e]

namespace Palette

variable (P : J.Palette)

def gap (z : Z) (s : P.Sheet) := Z.frac P.m z + s.up

lemma gap_m (z s) : P.m • pr (P.gap z s) = pr z := by
  rw [gap,map_add,s.pr_up,smul_add,s.val_killed,add_zero,←map_nsmul,Z.nsmul_frac]

lemma gap_main {z} (hz : pr z ∈ J.paint) (s) : pr (P.gap z s) ∈ J.main :=
  E.level_mono P.paint_mul_dvd (E.nsmul_level.mp ((P.gap_m z s).symm ▸ hz))

private lemma wash_candle (c : J.Clean w) {z} (hz : pr z ∈ J.main)
    {s} (hy : E.rho w (pr (P.gap z s)) < 1) (q : P.Word) (x : Grid J.d) :
    Close w (E.rho w (pr (P.gap z s)))
      (Grid.chi P.m q.val s * J.incl (J.candle z (P.input q x)))
      (J.incl (J.lamp z x.val)) := by
  have hx := grid_mono J.d_dvd x.up_mem
  have a := c.halo q.val (b := pr (x.up-J.b.up))
    (by rw [map_sub,pr_up]; exact c.buoy hx)
    (by rw [map_sub,pr_up,←add_sub_assoc]
        exact c.buoy ((grid _).add_mem (grid_mono P.m_dvd q.val.prop) hx))
    hy
  rw [show pr (P.gap z s) = pr (Z.frac _ z) + s.val by rw [gap,map_add,s.pr_up],
    E.T.halo_add_grid,E.T.halo_eq q.val.pr_up,Z.nsmul_frac,
    J.beam_candle hz (main_of_grid hx) (main_of_grid (grid_mono P.m_dvd q.val.up_mem)),
    ← mul_div_assoc] at a
  have r := a.scale (c.quote_le (J.candle_quote hz hx))
  rw [mul_div_cancel₀ _ ((map_ne_zero J.incl).mpr (J.candle_ne hz (main_of_grid hx))),mul_one] at r
  rw [gap,map_add,s.pr_up]
  exact r

private lemma step (z' z s' s) :
    ∃ i, pr (J.notch z' (P.half s') false - J.notch z (P.half s) i) =
      P.a • pr (P.gap (z'-z) (s'-s)) := by
  obtain ⟨i,e⟩ : ∃ i, (mark (P.half s')).val - pr (bead (P.half s) i) =
      P.a • (s'-s).val := by
    rcases P.mark_diff s' s with e|e
    · exact ⟨false,by simpa only [bead,Bool.false_eq_true,↓reduceIte,Grid.pr_up]⟩
    refine ⟨true,?_⟩
    have h := (mark (P.half s)).val_killed
    rw [bead,ite_eq_left rfl,map_sub,Grid.pr_up,Grid.pr_up,
      sub_eq_add_neg t.val, neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using h :
        (mark (P.half s)).val + (mark (P.half s)).val = 0),
      add_comm t.val, ← sub_sub, e]; abel
  refine ⟨i,?_⟩
  rw [notch,notch,sub_sub_sub_cancel_right,add_sub_add_comm,←map_sub,gap,
    map_add,map_add,map_sub pr,show bead _ false = (mark (P.half s')).up by rfl,Grid.pr_up,e,
    Grid.pr_up,smul_add,←map_nsmul]
  apply congrArg (fun f ↦ pr f + _)
  rw [m,mul_comm 2,Z.frac_mul,Z.nsmul_frac]

theorem wash (c : J.Clean w) {z' z} (hz' : pr z' ∈ J.paint) (hz : pr z ∈ J.paint)
    {s' s} (hy : E.rho w (pr (P.gap (z'-z) (s'-s))) < 1) :
    ∃ d : J.K, w.v (J.incl d) ≤ 1 ∧ ∀ q x,
      Close w (E.rho w (pr (P.gap (z'-z) (s'-s))))
        (J.incl (P.eval z' s' q x))
        (J.incl (d * J.lamp (z'-z) x.val * P.eval z s q x)) := by
  obtain ⟨i,e⟩ := P.step z' z s' s
  obtain ⟨d,hd,dx⟩ := c.exchange_two
    (J.notch_guard hz (P.half s) i).full
    (J.notch_guard hz' (P.half s') false).full
    (J.notch_guard hz (P.half s) (!i)).full
    (J.notch_guard hz' (P.half s') (!false)).full
    (z := z'-z) (by rw [J.notch_add,J.notch_add]; abel)
    hy
    (by rw [e]; exact E.rho_nsmul_le ..)
    (by rw [← P.gap_m _ (s'-s)]; exact E.rho_nsmul_le ..)
  refine ⟨d,hd,fun q x ↦ ?_⟩

  specialize dx _ (P.input_mem q x)
  have mul_dab (z b i x) :
      E.T.psi (J.notch z b i) x * E.T.psi (J.notch z b (!i)) x = J.dab z b x := by
    cases i
    · rfl
    · exact mul_comm ..
  rw [mul_dab,mul_dab] at dx
  have ratio := dx.mul (Close.refl dx.nonneg (c.quote_le (J.dab_inv false (P.input_mem q x))))
  rw [←div_eq_mul_inv,mul_assoc (_ * _),←div_eq_mul_inv,
    ← P.incl_letter hz',← P.incl_letter hz] at ratio
  rw [eval,eval,map_mul,P.incl_sign,map_mul,map_mul,map_mul,P.incl_sign]
  apply (ratio.scale (P.chi_unit s' q w).le).trans
  have hm : pr (z'-z) ∈ J.main := by rw [map_sub]; exact J.paint_main (J.paint.sub_mem hz' hz)
  have e := (P.wash_candle c hm hy q x).scale (P.chi_unit s q w).le
  rw [← mul_assoc,← Bichar.add_right,add_sub_cancel] at e
  convert (e.scale hd).mul (Close.refl dx.nonneg (c.quote_le (P.letter_quote hz (P.half s) q x)))
    using 1 <;> ring

end Palette
end OAI.NumberTheory.RankCircuits.EC.Job
