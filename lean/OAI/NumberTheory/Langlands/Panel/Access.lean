module

public import OAI.NumberTheory.Langlands.Panel.Session.Circuit.Domestic
public import OAI.NumberTheory.Langlands.Rare
import OAI.NumberTheory.Langlands.Union
import OAI.NumberTheory.Langlands.LayoutScore
import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.RelA.Rank
import OAI.NumberTheory.Langlands.PagesProd

/-! Domesticity of early frames using rare movement along access edges. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

def Campaign.Access {C : Ac.{0}} [Abel C] [Measured C] {X : C} (c : Campaign X)
    {ι : Type} (L : Layout X ι) (R : ι → c.Hi → Prop) : Prop :=
  L.defect (len C) ≤ c.fee ∧
  ∀ j, ∃ (κ : Type) (_ : Fintype κ) (N : Layout X κ) (f : κ → ι) (g : κ → c.Hi),
    N.defect (len C) ≤ c.fee ∧
    N.Refines (len C) L f c.fee ∧ N.Refines (len C) (c.high j) g c.fee ∧
    ∀ i, 0 < len C (N.split.block i).obj → R (f i) (g i)

section
variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
variable {X : C} {Ω : Type} (P : Panel Ω C D)

private theorem mark_eq {κ : Type} [Fintype κ] (N : Layout X κ) (x t) :
    P.mark N x t = ⨆ i, (P.J.map (N.split.block i).incl).push
      (P.slice _ (x i) t) := by
  rw [mark,← (P.mixedCut_stable N.split x t).sup_block, Finset.sup_univ_eq_iSup]
  refine iSup_congr fun i => ?_
  rw [mixedCut, Split.mix_inf_block, P.push_slice, ← P.exactJ.sub_range,
    Sb.range_incl, P.exactJ.sub_block]

variable [BookAPI] [Finite Ω] [Nonempty Ω]

private theorem rare_mark {κ : Type} [Fintype κ] {b r V : ℝ} (hr : 0 < r)
    (hV : 0 < V) (hv : P.rate * b ≤ V) (N : Layout X κ) (e : κ → Equiv.Perm Ω)
    (a : κ → Reading Ω)
    (ha : ∀ i, 0 < len C (N.split.block i).obj →
      Reading.Ramp b ((a i).comap (e i)) (a i) 8) (t : ℝ) :
    gap (P.twist N e (P.mark N (fun i => (a i).negPoint) t))
      (P.mark N (fun i => (a i).negPoint) (t-8*r)) ≤
        len C N.obj * (8 * Real.exp (-(r^2)/(2*V))) := by
  have htw : P.twist N e (P.mark N (fun i => (a i).negPoint) t) =
      P.mark N (fun i => ((a i).comap (e i)).negPoint) t := by
    simp only [Reading.negPoint_comap]
    exact P.mixedCut_splitGate ..
  rw [htw,mark_eq,mark_eq,N.split.len_eq (len C),Finset.sum_mul]
  apply (gap_iSup ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  apply ((P.J.map (N.split.block i).incl).asRel.gap_push ..).trans
  have nn := (len C).nonneg (N.split.block i).obj
  rcases nn.lt_or_eq with hi|hi
  · simpa using! P.rare_ramp _ hr hV hv (ha i hi) t
  · apply LE.le.trans _ (show 0 ≤ len C (N.split.block i).obj * (8 * Real.exp (-(r^2)/(2*V))) by
      positivity)
    apply (gap_mono_left le_top _).trans
    rw [gap,Sb.rk_top,P.len_J,← hi]
    exact sub_nonpos.mpr (rk_nonneg _)

theorem rare_latch {ι : Type} [Finite ι] {b r V : ℝ} (hr : 0 < r)
    (hV : 0 < V) (hv : P.rate * b ≤ V) {c : Campaign X} (hd : c.fee ≤ 1)
    (hlen : len C X ≤ 16) {L : Layout X ι} {e : c.Hi → Equiv.Perm Ω} {a : ι → Reading Ω}
    (h : c.Access L (fun i j => Reading.Ramp b ((a i).comap (e j)) (a i) 8)) (t) :
    c.Latches P e (P.stamp L (P.mark L (fun i => (a i).negPoint) t))
      (P.stamp L (P.mark L (fun i => (a i).negPoint) (t-8*r)))
      (17 * (8 * Real.exp (-(r^2)/(2*V))) + 3 * c.fee) := by
  intro j
  obtain ⟨κ,_,N,f,g,hn,hf,hg,hrm⟩ := h.2 j
  apply latch_mark _ _ _ hg hf
  apply (rare_mark P hr hV hv N (e ∘ g) (a ∘ f) hrm t).trans
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith [(abs_le.mp ((N.pack.variation_le_defect ..).trans (hn.trans hd))).2]

end

theorem Campaign.Access.mono {C : Ac.{0}} [Abel C] [Measured C] {X : C} {c : Campaign X}
    {ι : Type} {L : Layout X ι} {R T : ι → c.Hi → Prop} (h : c.Access L R)
    (hm : ∀ i j, R i j → T i j) :
    c.Access L T := by
  refine ⟨h.1,fun j => ?_⟩
  obtain ⟨κ,F,N,f,g,d,l,r,v⟩ := h.2 j
  exact ⟨κ,F,N,f,g,d,l,r,fun i hi => hm _ _ (v i hi)⟩

namespace Session.Circuit
open Filter Topology

variable {τ : Type} {U : UFrame τ} {Ω ι : τ → Type} {S : Session U Ω} (w : S.Circuit)

/-- Rare errors are negligible. -/
structure Burst : Prop where
  pos : ∀ᶠ i in U.f, 0 < (S.P i).rate
  limit (r : ℝ) (hr : 0 < r) :
    Tendsto (fun i => (w.c i).tax * Real.exp (-r / (S.P i).rate)) U.f (𝓝 0)

variable [BookAPI] [API] [∀ i, Finite (ι i)] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem domestic_early (hB : w.Burst) {b : ℝ} (hb : 0 < b)
    {L : S.Layouts ι} {e : ∀ i, w.Hi i → Equiv.Perm (Ω i)}
    {a : ∀ i, ι i → Reading (Ω i)}
    (hc : S.Calm (fun i j => (a i j).negPoint))
    (h : ∀ᶠ i in U.f, (w.c i).Access (L i)
      (fun j k => Reading.Ramp b ((a i j).comap (e i k)) (a i j) 8)) :
    w.Domestic e (S.eval L (fun i j => (a i j).negPoint)) := by
  apply domestic_eval e (Clean.of_rate w.fee (h.mono fun _ h => h.1)) hc
  intro t s hst
  let r := (t-s)/8
  have hr : 0 < r := by unfold r; linarith
  let V i := (S.P i).rate * b
  refine ⟨fun i => 17 * (8 * Real.exp (-(r^2)/(2 * V i))) + 3*(w.c i).fee, ?_, ?_⟩
  · have h₁ := ((hB.limit (r^2/(2*b)) (by positivity)).const_mul (17*8)).add (w.rate.const_mul 3)
    rw [mul_zero,mul_zero,add_zero] at h₁
    refine h₁.congr fun i => ?_
    have he : -(r^2)/(2 * V i) = -(r^2/(2*b)) / (S.P i).rate := by
      dsimp [V]; ring
    dsimp only
    rw [he]
    ring
  · filter_upwards [hB.pos,S.size,w.good,w.fee.eventually (ge_mem_nhds zero_lt_one),h]
      with i hp hs hg hd hi
    have := hg.pos
    refine ⟨by positivity, ?_⟩
    rw [show s = t - 8*r by dsimp [r]; ring]
    exact rare_latch _ hr (show 0 < V i from mul_pos hp hb) (le_refl (V i)) hd hs hi t

end Session.Circuit
end OAI.NumberTheory.Langlands.Panel
