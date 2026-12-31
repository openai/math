module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AirPrice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Radio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Program

/-!
# Flattened seats
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

namespace AirOK

open Var
variable {M : ModeAlg} {X : I → Clear V R} (h : AirOK U X)
variable (k : ∀ i, Cabinet D M (X i))

def cabinet : Cabinet D M h.fly where
  fee ij := (k ij.1).fee ij.2
  seat p x b := h.lift (fun i => (k i).seat p x b)

lemma duo (r) (a a') (d : (h.cabinet k).Duo r a a') :
    ∃ l l', h.lift l = a ∧ h.lift l' = a' ∧ ∀ i, (k i).Duo r (l i) (l' i) := by
  cases d with
  | idle g => refine ⟨_,_,?_,?_,fun _ => .idle g⟩ <;> rfl
  | pair p x b g => refine ⟨_,_,?_,?_,fun _ => .pair p x b g⟩ <;> rfl

variable [TopologicalSpace G] [T2Space G]

omit [Serre.Available.{0}] in
lemma compact_limit {T : Type} [TopologicalSpace T] {K : Set T} (hc : IsCompact K)
    (U : UFrame I) (f : I → T) (hf : ∀ i, f i ∈ K) :
    ∃ t ∈ K, Tendsto f U.f (𝓝 t) := by
  refine hc.ultrafilter_le_nhds (U.ultra.map f) (le_principal_iff.mpr ?_)
  change ∀ᶠ i in U.f, f i ∈ K
  exact Eventually.of_forall hf

omit [Serre.Available.{0}] in
lemma compact_double {T : Type} [TopologicalSpace T] [T2Space T]
    {f : (Σ _ : I, J) → T} {t : T} (ht : Tendsto f (double U V).f (𝓝 t))
    {K : Set T} (hc : IsCompact K) (hf : ∀ ij, f ij ∈ K) :
    ∃ g, Tendsto g U.f (𝓝 t) ∧ ∀ i, Tendsto (fun j => f ⟨i,j⟩) V.f (𝓝 (g i)) := by
  choose g hg l using fun i => compact_limit hc V (fun j => f ⟨i,j⟩) (fun j => hf _)
  obtain ⟨s,-,q⟩ := compact_limit hc U g hg
  exact ⟨g,tendsto_nhds_unique (tendsto_double l q) ht ▸ q,l⟩

variable {π : TimeGroup G → M.Mat}

lemma offer (cont : Continuous π) (unit : ∀ z, π z ∈ unitary M.Mat)
    (p : unitary M.Mat) (x : Fin 2 → ℝ)
    (a) (d : (h.cabinet k).Offer (gain π) (fun j => x j • p.val) a) :
    ∃ (l : ∀ i, Port D (X i)) (u : I → unitary M.Mat) (s : I → ℝ),
      h.lift l = a ∧ Tendsto (fun i => (u i).val) U.f (𝓝 p.val) ∧
      Tendsto s U.f (𝓝 1) ∧
      ∀ i, (k i).Offer (gain π) (fun j => s i • x j • (u i).val) (l i) := by
  cases d with
  | idle g =>
    refine ⟨_,fun _ => p,fun _ => 1,?_,tendsto_const_nhds,tendsto_const_nhds,fun _ => .idle ?_⟩
    · rfl
    · simpa only [one_smul] using g
  | raw q y b g =>
    refine ⟨_,fun _ => p,fun _ => 1,?_,tendsto_const_nhds,tendsto_const_nhds,
      fun _ => .raw q y b (fun j => by simpa only [one_smul] using g j)⟩
    rfl
  | moved q y b z t c l g =>
    obtain ⟨K,hc,hz⟩ := c
    obtain ⟨f,ft,lf⟩ := compact_double l hc hz
    let u (t) : unitary M.Mat := ⟨π t, unit t⟩
    let s (t : TimeGroup G) := Real.sqrt t.scale
    have pos : s t ≠ 0 := (Real.sqrt_pos.mpr t.scale_pos).ne'
    refine ⟨_,fun i => p * (u t)⁻¹ * u (f i),fun i => s (f i) / s t,
      ?_,?_,?_, fun i => .moved q y b _ (f i) ⟨K,hc,fun j => hz _⟩ (lf i) (fun j => ?_)⟩
    · rfl
    · have t1 := (tendsto_const_nhds (x := (p * (u t)⁻¹).val)).mul ((cont.tendsto t).comp ft)
      change Tendsto _ _ (𝓝 (p * (u t)⁻¹ * u t).val) at t1
      rw [inv_mul_cancel_right] at t1
      exact t1
    · have cs : Continuous s := TimeGroup.continuous_scale.sqrt
      simpa only [div_self pos,Function.comp_apply] using (((cs.tendsto t).comp ft).div_const (s t))
    · have e : π t * ((u t)⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel (u t))
      change (s (f i) / s t) • x j • (p.val * ((u t)⁻¹).val * π (f i)) =
        _ * (s (f i) • π (f i))
      rw [mul_assoc,← smul_mul_assoc,g,
        show gain π t = s t • π t from rfl,
        mul_smul_comm,smul_mul_assoc, mul_assoc, ← mul_assoc (π t),e,one_mul,
        smul_smul, div_mul_cancel₀ _ pos, mul_smul_comm]

lemma drift (cont : Continuous π) (unit : ∀ z, π z ∈ unitary M.Mat)
    (w : Tree) (p : Phase M w) (x : w.channel → ℝ) (a : w.pos → Port D h.fly)
    (o : ∀ j, (h.cabinet k).Offer (gain π) (fun t => Phase.probe p x (j,t)) (a j)) :
    ∃ (l : ∀ i, w.pos → Port D (X i)) (d : Drift M I w),
      (∀ j, h.lift (fun i => l i j) = a j) ∧ d.Follows U p ∧
        ∀ i j, (k i).Offer (gain π) (fun t => d.probe i x (j,t)) (l i j) := by
  choose l u s e t r q using fun j =>
    h.offer k cont unit (p j) (fun t => x (j,t)) _ (o j)
  exact ⟨fun i j => l j i, ⟨fun i j => u j i,fun i j => s j i⟩,e,⟨t,r⟩,fun i j => q j i⟩

end AirOK

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
