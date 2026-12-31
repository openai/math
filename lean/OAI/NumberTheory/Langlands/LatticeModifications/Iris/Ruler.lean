module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Pad

/-!
# Choosing wells: ruler parameters

All caps must be logarithmic rational notes. Taking successively smaller
ones suffices; the final selector slope can be arbitrarily small.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Wall Filter _root_.Topology

lemma openings {l u s F A : ℝ} {d : ℕ} (hl : 0 < l) (hu : l < u) (hF : 0 < F)
    (hs : s < F*A*u^d - F*A*l^d) (hs' : 0 < s) :
    ∃ L ∈ Set.Ioo l u, ∃ ζ ∈ Set.Ioo 0 u, ∃ ε > (0 : ℝ), ε < A ∧
      s + F*(A+ε)*L^d < F*(A-ε)*ζ^d := by
  have hA : 0 < A := by
    by_contra! h
    exact (hs'.trans hs).not_ge <| sub_nonpos.mpr <| mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ hl.le hu.le _) (mul_nonpos_of_nonneg_of_nonpos hF.le h)
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      s + F*(A+ε)*(l+ε)^d < F*(A-ε)*(u-ε)^d := by
    apply ((isOpen_lt (f := fun ε => s + F*(A+ε)*(l+ε)^d)
      (g := fun ε => F*(A-ε)*(u-ε)^d) (by fun_prop) (by fun_prop)).eventually_mem
        (x := 0) ?_).filter_mono nhdsWithin_le_nhds
    simpa only [Set.mem_ofPred_eq,add_zero,sub_zero] using (lt_sub_iff_add_lt.mp hs)

  obtain ⟨ε,e,he,he'⟩ :=
    (ev.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT <| lt_min (sub_pos.mpr hu) hA))).exists
  obtain ⟨hle,hA'⟩ := lt_min_iff.mp he'
  exact ⟨l+ε,⟨by linarith,by linarith⟩,u-ε,⟨by linarith,by linarith⟩,ε,he,hA',e⟩

structure Pitch where
  D : ℝ
  t : ℝ
  a : ℝ
  L : ℝ

namespace Pitch
variable (p : Pitch)

def b := p.D*p.a

structure Tuned (R : Roster) (r r₀ l u ζ L T k H N : ℝ) : Prop where
  L_eq : p.L = L
  L_pos : 0 < p.L
  D : Arcade.Allows (R := R) r p.D
  D2 : Arcade.Allows (R := R) r (2*p.D)
  D3 : Arcade.Allows (R := R) r (3*p.D)
  D4 : Arcade.Allows (R := R) r (4*p.D)
  D_cap : p.D ≤ r₀
  D_profit : Arcade.Allows (R := R) (T/4) p.D
  D_small : N * p.L * (2*p.D) ≤ H
  t : Arcade.Allows (R := R) r p.t
  t_le : p.t ≤ p.D
  w_small : u*p.t ≤ H
  w_high : u*p.t ≤ (p.L-l)*p.D
  w_low : 2*p.b ≤ u*p.t
  margin : ζ ≤ u - 2*p.b/p.t
  a : p.a ∈ Set.Ioc 0 k
  small : N * p.a * (3*p.D) ≤ H/2

private theorem small_note (R : Roster) {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∃ x > 0, R.Note x ∧ P x := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨x, ⟨hx,hx'⟩, hn⟩ := note_small R hε
  exact ⟨x,hx,hn,h (by simpa [Real.dist_eq,hx,abs_of_pos hx] using hx')⟩

private theorem ev (f : ℝ → ℝ) (c : Continuous f) {b : ℝ} (h : f 0 < b) :
    ∀ᶠ x in 𝓝 0, f x ≤ b :=
  (c.tendsto _).eventually (ge_mem_nhds h)

lemma tune (R : Roster) {r r₀ l u ζ L T k H : ℝ}
    (hr : 0 < r) (hr₀ : 0 < r₀) (hl : 0 < l) (hL : l < L) (hz : ζ ∈ Set.Ioo 0 u)
    (hT : 0 < T) (hk : 0 < k) (hH : 0 < H) (N : ℝ) :
    ∃ p : Pitch, p.Tuned R r r₀ l u ζ L T k H N := by
  obtain ⟨D, hD, nD, D₁,D₂,D₃,D₄⟩ := small_note R <|
    (ev (fun x => 4*x) (by fun_prop) (b := r) (by simpa)).and <|
    (ev id continuous_id hr₀).and <| (ev id continuous_id (by show 0 < T/4; positivity)).and <|
      ev (fun x => N * L * (2*x)) (by fun_prop) (b := H) (by simpa)

  obtain ⟨t, ht, nt, t₀, t₁,t₂⟩ := small_note R <|
    (ev id continuous_id hD).and <|
    (ev (fun x => u*x) (by fun_prop) (b := H) (by simpa)).and <|
    ev (fun x => u*x) (by fun_prop) (b := (L-l)*D)
      (by simpa using (mul_pos (sub_pos.mpr hL) hD))
  obtain ⟨a, ha, -, ak, az, asmall⟩ := small_note R <|
    (ev id continuous_id hk).and <|
    (ev (fun x => 2 * (D*x)) (by fun_prop) (b := (u-ζ)*t)
      (by simpa using (mul_pos (sub_pos.mpr hz.2) ht))).and <|
    ev (fun x => N * x * (3*D)) (by fun_prop) (b := H/2) (by simp; positivity)
  have dr : D ≤ r := by linarith only [D₁,hD]
  have mult (n : ℕ) (hn : (n:ℝ) ∈ Set.Ioc 0 4) :
      Arcade.Allows (R := R) r (n*D) :=
    ⟨note_nat nD n,mul_pos hn.1 hD,(mul_le_mul_of_nonneg_right hn.2 hD.le).trans D₁⟩
  refine ⟨⟨D,t,a,L⟩,rfl,hl.trans hL,⟨nD,hD,dr⟩,?_,?_,?_,D₂,⟨nD,hD,D₃⟩,D₄,
    ⟨nt,ht,t₀.trans dr⟩,t₀,t₁,t₂,?_,?_,⟨ha,ak⟩,asmall⟩
  · exact_mod_cast mult 2 (by norm_num [Set.mem_Ioc])
  · exact_mod_cast mult 3 (by norm_num [Set.mem_Ioc])
  · exact_mod_cast mult 4 (by norm_num [Set.mem_Ioc])
  · exact az.trans <| mul_le_mul_of_nonneg_right (sub_le_self u hz.1.le) ht.le
  · exact le_sub_comm.mp ((div_le_iff₀ ht).mpr az)

end Pitch
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
