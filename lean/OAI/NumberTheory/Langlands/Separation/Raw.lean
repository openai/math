module

public import OAI.NumberTheory.Langlands.WordLens
import OAI.NumberTheory.Langlands.Separation.Tuned
import OAI.NumberTheory.Langlands.Separation.FlatPacket
import OAI.NumberTheory.Langlands.RankStair.ArrayBalance
import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.Score.NormalizedD1
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.NormalizedBounds

/-!
# Raw additive families

From tuned chains, grade on the base level and center in bins.
Use chain geometry and slice projection to get a flat packet,
hence additivity.
-/

namespace OAI.NumberTheory.Langlands.Separation

open Score Filter

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    {L : ℕ} {E : C}

@[expose] public section

structure AdditiveTest (N : ℕ) (ε : ℝ) (s : ∀ n, Finset (Gate L n))
    (Z : WordFamily L E) : Prop where
  positive : 0 < len C E
  bounded : ∀ n, (Z n).Bounded
  sym : ∀ n ≤ N, SymmetricWord (Z n)
  motion : ∀ n ≤ N, ∀ g ∈ s n, (Z n).moved2 g ≤ ε
  add : ∀ n m, n+m ≤ N →
    (front Z n m + back Z n m).nd2 (Z (n+m)) ≤ ε

structure RawTest (N : ℕ) (H η ε : ℝ) (s : ∀ n, Finset (Gate L n))
    (Z : WordFamily L E) : Prop extends AdditiveTest N ε s Z where
  mass : η ≤ (Z 1).nd1 0
  norm : ∀ n ≤ N, (Z n).nd2 0 ^ 2 ≤ n*H + ε
def UniformRaw (P : ClassPred) : Prop :=
  ∃ H > 0, ∃ η > 0, ∀ N : ℕ, 0 < N → ∀ t : ℕ, ∀ ε > 0, ∀ᶠ L in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      P C → ∀ s : ∀ n, Finset (Gate L n), (∀ n, (s n).card ≤ t) →
        ∃ E : C, ∃ Z : WordFamily L E, RawTest N H η ε s Z

end

noncomputable section

private def sizeCap (N : ℕ) (H : ℝ) := Real.sqrt (N*H) + 1
private def loss (N : ℕ) (H δ : ℝ) := N * δ + 2 * sizeCap N H * δ

variable {N : ℕ} {H η δ : ℝ} {s : ∀ n, Finset (Gate L n)} {D : WordFamily L E}

namespace Tuned

variable (h : Tuned N H η δ s D)
include h

private theorem nested {n m} (hn : n ≤ m) (hm : m ≤ N) (e : Fin n ↪ Fin m) :
    (D m).nd2 (place e (D n)) ^ 2 ≤ ((m:ℝ)-n) * stepSq D (N-1) := by
  rw [← h.chord_eq hn hm]
  apply (h.chord_high hn hm).trans
  rcases Nat.eq_zero_or_pos N with h0|hpos
  · rw [show m = N from by omega]
  exact mul_le_mul_of_nonneg_left (h.step_mono (by omega) (by omega))
    (by exact sub_nonneg.mpr (by exact_mod_cast hn))

variable {B : Score (Sb E)}
    (hb : ∀ {n} (e : Fin 0 ↪ Fin n), place e (D 0) = B.diag _)
    {k : ℕ} {c : RankStair k (Sb E)} {t : Fin k → ℝ}
    (bins : c.Bins t δ B)
    (hp : 0 < N) (hd : 0 ≤ δ)

omit h [QLinear C] in
private theorem small (bins : c.Bins t δ B) (hd : 0 ≤ δ) (n : ℕ) :
    (c.rinse t (B.diag (Words L n))).nd2 0 ≤ δ :=
  ((bins.residual_rinse _).mono (neg_nonpos.mpr hd) le_rfl).nd2_zero_le hd

include hb bins hd

private theorem mass_rinse : η - δ ≤ (c.rinse t (D 1)).nd1 0 := by
  have g := h.mass
  rw [stepMass, hb, nd1_comm, ← bins.nd1_rinse_diag] at g
  have hr := (bins.residual_rinse (Words L 1)).l2
  have hz := (c.bounded_rinse t (h.bounded 1)).l2
  have tr := g.trans (nd1_triangle hr.l1 n_l2_zero.l1 hz.l1)
  rw [nd1_comm 0] at tr
  linarith [(nd1_le_nd2 hr n_l2_zero).trans (small bins hd 1)]

omit h hb bins hd in
private theorem arith {x y v D R δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hR : y ≤ R-1) (he : |x-y| ≤ δ) (h₁ : y^2 ≤ v) (h₂ : v ≤ y^2+D)
    (hδ : δ ≤ 1) :
    x ≤ R ∧ |x^2-v| ≤ D + 2*R*δ := by
  have h : x ≤ R := by linarith [(abs_le.mp he).2]
  have hsq : |x^2-y^2| ≤ 2*R*δ := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hy)]
    exact mul_le_mul (by linarith) he (abs_nonneg _) (by linarith)
  exact ⟨h, abs_le.mpr ⟨by linarith [(abs_le.mp hsq).1], by linarith [(abs_le.mp hsq).2]⟩⟩

variable (hd1 : δ ≤ 1)
include hp hd1

private theorem norm {n} (hn : n ≤ N) :
    (c.rinse t (D n)).nd2 0 ≤ sizeCap N H ∧
      |(c.rinse t (D n)).nd2 0 ^ 2 - n * stepSq D (N-1)| ≤ loss N H δ := by
  have hr := (bins.residual_rinse (Words L n)).l2
  have hz := (c.bounded_rinse t (h.bounded n)).l2
  let y := (D n).nd2 (B.diag _)
  have h₁ : y^2 ≤ n * stepSq D (N-1) := by
    simpa only [hb, Nat.cast_zero, sub_zero] using
      h.nested (Nat.zero_le n) hn (Fin.castLEEmb (Nat.zero_le n))
  have h₀ : n * stepSq D 0 ≤ y^2 := by
    simpa only [chordSq, hb, Nat.cast_zero, sub_zero] using h.chord_low (Nat.zero_le n) hn
  have hc := h.cost (N-1) (by omega)
  refine arith (nd2_nonneg ..) (nd2_nonneg ..) ?_ ?_ h₁ ?_ hd1
  · rw [sizeCap, add_sub_cancel_right]
    apply Real.le_sqrt_of_sq_le
    exact h₁.trans (mul_le_mul (by exact_mod_cast hn) hc (stepSq_nonneg ..) (by positivity))
  · rw [nd2_comm (D n), ← bins.nd2_rinse_diag, nd2_comm (c.rinse t (B.diag _))]
    rw [abs_sub_le_iff]
    have f := nd2_triangle hz n_l2_zero hr
    rw [nd2_comm 0] at f
    constructor <;> linarith [small (L := L) bins hd n, nd2_triangle hz hr n_l2_zero]
  · calc
      _ ≤ n * (stepSq D 0 + δ) :=
        mul_le_mul_of_nonneg_left (h.flat _ (by omega)) (by positivity)
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add h₀ (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd)

omit h hb bins hd hp hd1 [QLinear C] in
private theorem rinse_place (c : RankStair k (Sb E)) (t : Fin k → ℝ)
    {n m} (e : Fin n ↪ Fin m) (F : WordScore L n E) :
    c.rinse t (place e F) = place e (c.rinse t F) :=
  c.rinse_flag t _

private theorem ortho {n} (hn : n < N) :
    (place (Fin.castAddEmb 1) (c.rinse t (D n))).npair
      (place (Fin.natAddEmb n) (c.rinse t (D 1))) ≤ loss N H δ := by
  rw [npair_comm, ← rinse_place, ← rinse_place]
  have u := drops_place (h.drops hp) (Fin.natAddEmb n)
  rw [← place_trans, hb, show Fin.natAddEmb n (Fin.last 0) = Fin.last n from rfl] at u
  refine (bins.pair_rinse_le u (l2_place _ (h.l2 n))
    (fun g => apart_last.fixed _ g)).trans ?_
  rw [rinse_place]
  have hr := (bins.residual_rinse (Words L (n+1))).l2
  have hz := l2_place (Fin.castAddEmb 1) (c.bounded_rinse t (h.bounded n)).l2
  have e := (abs_le.mp (abs_npair_sub_le hr n_l2_zero hz)).2
  rw [nd2_place_zero] at e
  have zero : ∀ X : WordScore L (n+1) c.SplitAux, npair 0 X = 0 := by
    intro X
    simp [npair]
  rw [zero, sub_zero] at e
  refine (e.trans (mul_le_mul (small bins hd _)
    (h.norm hb bins hp hd hd1 hn.le).1 (nd2_nonneg ..) hd)).trans ?_
  have r : 0 ≤ sizeCap N H := by unfold sizeCap; positivity
  unfold loss
  nlinarith [mul_nonneg (Nat.cast_nonneg N) hd, mul_nonneg r hd]

private theorem packet :
    FlatPacket N (stepSq D (N-1)) (loss N H δ) (sizeCap N H)
      (fun n => c.rinse t (D n)) where
  l2 n := (c.bounded_rinse t (h.bounded n)).l2
  size _ hn := (h.norm hb bins hp hd hd1 hn).1
  norm _ hn := (h.norm hb bins hp hd hd1 hn).2
  nested n m hn hm e := by
    rw [← rinse_place]
    refine le_trans ?_ (h.nested hn hm e)
    exact pow_le_pow_left₀ (nd2_nonneg ..)
      (c.nd2_rinse t (h.l2 _) (l2_place _ (h.l2 _))) _
  ortho _ hn := h.ortho hb bins hp hd hd1 hn

end Tuned

open _root_.Topology

private theorem choose_delta (N : ℕ) (H : ℝ) {η ε : ℝ} (hy : 0 < η) (he : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ δ ≤ η/2 ∧ δ ≤ ε ∧ loss N H δ ≤ ε ∧
      Real.sqrt (loss N H δ +
        2*N*(loss N H δ + Real.sqrt (5*loss N H δ) * sizeCap N H)) ≤ ε := by
  apply (Eventually.exists (f := 𝓝[>] (0:ℝ)))
  have l : Tendsto (loss N H) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (loss N H) := by unfold loss; fun_prop
    simpa [loss] using (c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have r := (l.add ((l.add (((l.const_mul 5).sqrt).mul_const (sizeCap N H))).const_mul (2*(N:ℝ)))).sqrt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (half_pos hy)),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds he),
    l.eventually (ge_mem_nhds he),
    r.eventually (ge_mem_nhds (by simpa using he))] with δ h h1 h2 h3 h4 h5
    using ⟨h,h1,h2,h3,h4,h5⟩

private theorem raw_of_tuned {P : ClassPred} (h : UniformTuned P) : UniformRaw P := by
  obtain ⟨H,hH,η,hy,h⟩ := h
  refine ⟨H,hH,η/2,half_pos hy,?_⟩
  intro N hp b ε he
  obtain ⟨δ,hd,h1,h2,h3,h4,h5⟩ := choose_delta N H hy he
  filter_upwards [h N b δ hd] with L h C _ _ _ _ hC s hs
  obtain ⟨E,D,g⟩ := h C hC s hs
  obtain ⟨B,hB,hb⟩ := g.base
  obtain ⟨k,c,t,bins⟩ := RankStair.exists_bins hB hd
  have r := g.packet hb bins hp hd.le h1
  refine ⟨c.SplitAux, fun n => c.rinse t (D n),
    ⟨?_, fun n => c.bounded_rinse t (g.bounded n), ?_, ?_,
      fun n m hn => (r.add hn).trans h5⟩,
    le_trans (by linarith) (g.mass_rinse hb bins hd.le), ?_⟩
  · rw [c.lenSplit]; exact g.positive
  · intro n hn p
    rw [← Tuned.rinse_place, g.sym hn]
  · intro n hn f hf
    rw [moved2, ← c.rinse_act]
    exact (c.nd2_rinse t (g.l2 _) ((g.l2 _).act f)).trans ((g.motion n hn f hf).trans h3)
  · intro n hn
    have hh := mul_le_mul_of_nonneg_left (g.cost (N-1) (by omega)) (Nat.cast_nonneg n)
    linarith [(abs_le.mp (r.norm n hn)).2]

public theorem raw_separating : UniformRaw (fun C => Separating C) :=
  raw_of_tuned descent.tuned

public theorem UniformMeso.raw {P : ClassPred} (h : UniformMeso P) : UniformRaw P :=
  raw_of_tuned h.light.tuned

end

end OAI.NumberTheory.Langlands.Separation
