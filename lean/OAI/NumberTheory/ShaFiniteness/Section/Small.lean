module
public import OAI.NumberTheory.ShaFiniteness.Section.Twist
public import OAI.NumberTheory.ShaFiniteness.Green.Asum
public import OAI.NumberTheory.ShaFiniteness.Adelic.Small
import OAI.NumberTheory.ShaFiniteness.Green.Clear
import OAI.NumberTheory.ShaFiniteness.Section.Descent

/-!
# Small spanning family on the twist

Clearing fixed local losses and taking traces of the eigenvectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real Module

variable {E : Geo}

structure SmallS (T : Twist E) (m : ℕ) (H : ℝ) (f : Pt → ℂ) : Prop where
  mem : f ∈ Sects E m 1
  cov : Covariant T.twist ⊥ f
  fee (w : World) (P) : feeS E m 1 w f P ≤ exp (winf H w)

def SmallSpan (T : Twist E) (m : ℕ) (H : ℝ) : Prop :=
  Submodule.span ℂ {f | SmallS T m H f} = Sects E m 1

variable {T : Twist E} {m : ℕ} {H : ℝ} {f : Pt → ℂ}

lemma SmallS.fin {p} (h : SmallS T m H f) (e : Pad p) (P) :
    feeS E m 1 (.fin e) f P ≤ 1 :=
  (h.fee _ _).trans_eq exp_zero

lemma SmallS.arch (h : SmallS T m H f) (g P) :
    feeS E m 1 (.inf g) f P ≤ exp H :=
  h.fee _ _

variable {K : Amb} [NumberField K] [NeZero m]

private lemma mem_span_smallS_of_trace (hk : T.Killed m) (hf : f ∈ Sects E m 1)
    (hv : Covariant T.twist K f)
    {B : ℝ} (hb : ∀ w P, feeS E m 1 w f P ≤ exp (winf B w))
    (hH : log (finrank ℚ K) + (adelicCost K + 1) + B ≤ H) :
    f ∈ Submodule.span ℂ {f | SmallS T m H f} := by
  refine hv.of_trace_mem T.twist_mul T.twist_one (small_span K) (fun x hx =>
    Submodule.subset_span ⟨?_, hv.trace T.twist_mul x, fun w P => ?_⟩)
  · exact Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (Sects.conj_twist hf hk _))
  rw [traceFn]
  let A := adelicCost K + 1
  refine (feeS_sum E m 1 w _ _ P (mul_nonneg (exp_pos (winf A w)).le
    (exp_pos (winf B w)).le) ?_).trans ?_
  · intro σ _
    rw [feeS_smul, ← archLift_apply, ← v_wact]
    refine mul_le_mul ?_ ?_ (feeS_nonneg ..) (exp_pos _).le
    · have v := hx (place K (wact w (archLift σ)))
      cases w <;> exact v
    · have eq : winf B w = winf B (wact w (archLift σ)) := by cases w <;> rfl
      rw [← T.twist_twist_inv (archLift σ) P, feeS_conj_twist hk, eq]
      exact hb ..
  · cases w with
    | inf =>
      rw [World.loss_inf,Finset.card_univ,NumberField.Embeddings.card]
      change _ * (exp A * exp B) ≤ exp H
      exact (mul_le_mul_of_nonneg_right (le_exp_log _) (by positivity)).trans (by
        rw [← mul_assoc, ← exp_add, ← exp_add]
        exact exp_le_exp.mpr hH)
    | fin => simp [winf,wbase]

lemma smallSpan_of_split_field (E : Geo) :
    ∃ C : ℝ, ∀ (T : Twist E) (m : ℕ) [NeZero m], T.Killed m →
      ∀ (K : Amb) [NumberField K], T.Defined K 0 → grid m ≤ Defined E K →
      ∀ {H : ℝ}, log (finrank ℚ K) + adelicCost K + C + 2 * log m ≤ H →
        SmallSpan T m H := by
  obtain ⟨a,ha,hclr⟩ := clear_slack E
  let c := 2 * log a + 2 * log (max 2 (E.Cgeo:ℝ))
  refine ⟨1+c, fun T m _ hk K _ hK hg H hH => ?_⟩
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ hf => hf.mem
  rw [← span_eigS, Submodule.span_le]
  rintro _ ⟨t,rfl⟩
  have ha' : (a:ℂ)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne')
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ hm, ← Submodule.smul_mem_iff _ ha']
  refine mem_span_smallS_of_trace hk
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Sects_eigS ..)))
    ((covariant_untwist hK).mpr ?_) (B := c + 2 * log m) ?_ (by linarith)
  · intro g h P
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_pow,map_natCast,
      map_eigS E g (hg t.property g h)]
  · intro w P
    rw [feeS_smul,map_pow]
    have b := feeS_eigS_bound E w t P
    cases w with
    | inf =>
      simp only [World.loss_inf, Geo.slack_inf] at b
      dsimp [winf,wbase,c]
      mist only [ha,Nat.pos_of_neZero m,b]
    | fin e =>
      simp only [winf,wbase,exp_zero]
      mist only [b,hclr _ e]

end OAI.NumberTheory.ShaFiniteness
