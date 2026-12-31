module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Ballet
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Wash
import OAI.Analysis.Langlands.Growth.Tactic

/-! Vanishing of local stack gaps. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}

private lemma stable {α : Type} [Finite α] (U : UFrame I) (f : I → α) :
    ∃ x, ∀ᶠ i in U.f, f i = x := by
  by_contra h
  have w : ∀ᶠ i in U.f, ∀ x, ¬f i = x :=
    eventually_all.mpr fun x => Ultrafilter.eventually_not.mpr (not_exists.mp h x)
  obtain ⟨_,hw⟩ := w.exists
  exact hw _ rfl

lemma under_repeat {j} (hc : s.Center j) {N : ℕ} (hN : 0 < N)
    (p : Nat.Primes) (d : ℤ) :
    ∃ c, ∀ l : ℤ, Repeat s N (fun _ => d - l) (fun i => under s j p c i - l) := by
  let y i := d + current p (j i) - current p ((s i).m^70)
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨_,hw⟩ := stable U (fun i => (y i : ZMod N))
  obtain ⟨o,ho⟩ := hw.exists
  let c := y o
  refine ⟨c,fun l => ?_⟩
  have big : ∀ᶠ i in U.f, |((d-l:ℤ):ℝ)| ≤ (s i).M^72 := by growth [s.huge]
  have margin : ∀ᶠ i in U.f,
      (s i).M^70 + 2*(s i).M^65 + |(c : ℝ) - l| ≤ (s i).M^72 := by growth [s.huge]
  filter_upwards [hw,hc,big,margin] with i eq k h b
  refine ⟨h,?_,?_⟩

  · have u : |(current p (j i) : ℝ)| ≤ 2*(s i).M^65 := by
      have w := current_bounds p (j i)
      have : |current p (j i)| ≤ (j i : ℤ) := abs_le.mpr (by omega)
      unfold Scale.M
      exact_mod_cast le_trans this (Int.ofNat_le.mpr k.2)
    have v : |(current p ((s i).m^70) : ℝ)| ≤ (s i).M^70 := by
      have w := current_bounds p ((s i).m^70)
      have : |current p ((s i).m^70)| ≤ ↑((s i).m^70) := abs_le.mpr (by omega)
      unfold Scale.M
      exact_mod_cast this
    unfold under Scale.deep
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [b,(abs_le.mp u).1,(abs_le.mp u).2,
      (abs_le.mp v).1,(abs_le.mp v).2, le_abs_self ((c:ℝ)-l),neg_le_abs ((c:ℝ)-l)]
  · rw [show d - l - (under s j p c i - l) = y i - c by unfold under Scale.deep y; abel]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (ho.trans eq.symm)


lemma visit_thin (X : Crumb) (p : Nat.Primes) (l : ℤ) :
    ∃ (Y : ℕ → Crumb) (w : ℕ → ℝ), (∀ n, (Y n).mass < w n) ∧
      (∀ n, Visit p X l (Y n)) ∧ (∀ n, (Y n).band = (Y 0).band) ∧
      Tendsto w atTop (𝓝 0) := by
  let Y (n) : Crumb :=
    ⟨X.band.shift ((l:ℝ)*logPrime p), X.age / octave n, div_pos X.pos (octave_pos _)⟩
  refine ⟨Y,fun n => 2*(Y n).mass,fun n => by linarith [(Y n).mass_pos],
    ?_,fun _ => rfl,?_⟩
  · exact fun n => ⟨rfl,n,(mul_div_cancel₀ X.age (octave_pos n).ne').symm⟩
  · have h : Tendsto octave atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have t := ((tendsto_const_nhds (x:=X.age)).div_atTop h).mul_const (Y 0).band.len
    have k := t.const_mul 2
    rw [zero_mul,mul_zero] at k
    exact k


namespace Gala
open Fwd.Delivery
variable [Gr.VelocityKit] {ι : Type} [Fintype ι]
  {z : Choir m s ι} {j : I → ℕ}
  {b : I → Bins} (a : Gala z j b)
variable {W : Window} (hw : W.p ∈ z.S)

section Thin

variable {w : ℕ → ℝ} {Y : ℕ → Crumb} (fit : ∀ n, (Y n).mass < w n)
    (band : ∀ n, (Y n).band = (Y 0).band)
    (slim : Tendsto w atTop (𝓝 0))
include band slim

private lemma fade {d : z.Lyric} (h : z.Sung j d) (t : ℝ) :
    Fading a.t w Y W.p W.a W.b
      (fun n => ((a.dOut (fit n) d).ge t).val)
      (fun n => ((a.wOut (fit n) hw 0 d).ge t).val) := by
  intro ε he
  obtain ⟨K,_,g⟩ := a.ticket h t he (Y 0).band.len_pos
  have u := (tendsto_tariff_thin w Y fit band slim).const_mul K
  rw [mul_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds (mul_pos he (sub_pos.mpr W.lt)))] with n hn
  obtain ⟨_,v⟩ := g (fit n) (by rw [band n]) hw
  refine ⟨_,v.mono W.lt le_rfl ?_⟩
  rw [←mul_div_assoc] at hn
  rw [←mul_assoc]
  exact ((div_lt_iff₀ (Y n).mass_pos).mp hn).le


lemma rinse {d e : z.Lyric} (h : z.Sung j d) (k : z.Sung j e) :
    Tendsto (fun n =>
      (a.wOut (fit n) hw 0 d).pair (a.wOut (fit n) hw 0 e)
        - (a.dOut (fit n) d).pair (a.dOut (fit n) e)) atTop (𝓝 0) :=
  wash a.good.tape W.lt fit _ _ _ _ _ _
    (fun n => ⟨a.d_law h (fit n),a.d_law k (fit n)⟩)
    (fun n => ⟨a.w_law h (fit n) hw 0,a.w_law k (fit n) hw 0⟩)
    (a.fade hw fit band slim h) (a.fade hw fit band slim k)

variable [DecidableEq ι]

lemma thin (dry : a.Dry) (k : ι) :
    Tendsto (fun n =>
      (a.wet hw (fit n)).voice.rowGap k (z.wRow j (Y n) W (fun _ => 0))) atTop (𝓝 0) := by
  refine (a.rinse hw fit band slim (z.aria_sung k a.center .low) (z.rest_sung k j)).congr ?_
  intro n
  have td := dry.tuned (fit n)
  have r := dry.row (fit n) k
  have w := (td.rowGap_nonneg r.ok).antisymm ((td.row_iff_gap r.ok).mp r)
  rw [Voice.rowGap, z.d_row] at w
  have e : (a.dOut (fit n) (z.aria k .low)).pair (a.dOut (fit n) (z.rest k)) = -1 :=
    (eq_neg_of_add_eq_zero_right w.symm)
  rw [Voice.rowGap, z.w_row, e, sub_neg_eq_add, add_comm]
  rfl

end Thin


variable [DecidableEq ι] {a} {r : Stencil ι z.n}
  (calm : a.Calm r) (dry : a.Dry) (hold : a.Tension)
  {X : Crumb} {w} (fit : X.mass < w)
include calm hold

lemma current_gap (d : ℤ) {l Y} (v : Visit W.p X l Y) {w'} (fit' : Y.mass < w') (t) :
    a.gap r fit hw (fun _ => d) t = a.gap r fit' hw (fun _ => d-l) t := by
  have n : 0 < m.period z.n := Inverse.pitchPeriod_pos ..
  obtain ⟨c,p⟩ := under_repeat a.center n W.p d
  have h := p 0
  simp only [sub_zero] at h
  rw [a.gap_repeat r fit hw (hold fit hw) h, calm hw fit v fit' c,
    a.gap_repeat r fit' hw (hold fit' hw) (p l)]

include dry

/-- Transfer the pivot gap at a thinner pitch to the increment of
the current stack gap on adding that pivot. -/
lemma insert_gap (d : ℤ) {k : ι} {t : Set ι} (ne : k ∉ t) :
    a.gap r fit hw (fun _ => d) (insert k t) ≤ a.gap r fit hw (fun _ => d) t := by
  let l := d - (r.slot k).val
  obtain ⟨Y,w',fit',v,band,slim⟩ := visit_thin X W.p l
  have thin := (((a.thin hw fit' band slim dry k).const_mul 2).sqrt.mul_const
    (√(Set.univ : Set ι).ncard)).const_add (a.gap r fit hw (fun _ => d) t)
  rw [mul_zero,Real.sqrt_zero,zero_mul,add_zero] at thin

  refine ge_of_tendsto' thin ?_
  intro n
  rw [current_gap hw calm hold fit d (v n) (fit' n),
    current_gap hw calm hold fit d (v n) (fit' n)]
  let u := r.play (z.palette j (Y n) W (fun _ => d-l))
  have uk : u k = z.wRow j (Y n) W (fun _ => 0) := by
    simp [u, Choir.palette,l]
  rw [← uk]
  exact (hold (fit' n) hw).gap_insert_le (a.wet_ok hw _ _) trivial (a.wet_ok hw _ _) ne

lemma no_gap (d : ℤ) (t) :
    a.gap r fit hw (fun _ => d) t ≤ 0 := by
  induction t, t.toFinite using Set.Finite.induction_on with
  | empty => exact (Voice.gap_empty ..).le
  | insert ne _ ih => exact (insert_gap hw calm dry hold fit d ne).trans ih

lemma no_row_gap (k) (l : ℤ) :
    (a.wet hw fit).voice.Row k (z.wRow j X W (fun _ => l)) := by
  have ng := no_gap hw calm dry hold fit (l + (r.slot k).val) Set.univ
  have h := (hold fit hw).row_of_gap (a.wet_ok hw fit _) (Set.mem_univ k)
    (a.wet_ok hw fit _) ng
  simpa only [Stencil.play,Choir.palette, add_sub_cancel_right] using h

lemma wet_of_calm : a.Wet where
  tuned fit _ hw := hold fit hw
  row fit _ hw := no_row_gap hw calm dry hold fit
  cycle fit _ hw := a.cycle_of_row r fit hw (hold fit hw) (no_row_gap hw calm dry hold fit)

end Gala


lemma curtain [Gr.VelocityKit] (o : Overture) (g : Ballet) : Encore := by
  intro I U E _ _ m s ι _ _ z count bake
  obtain ⟨r⟩ := Stencil.available z.season.pos count
  obtain ⟨j,hc,k⟩ := g z r bake
  have := Bins.many_neBot z.law.strong
  obtain ⟨b,⟨a⟩,t,c⟩ := ((z.gala bake hc).and ((o z hc).and k)).exists
  exact ⟨j,b,a,(t a).1,Gala.wet_of_calm (c a) (t a).1 (t a).2⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
