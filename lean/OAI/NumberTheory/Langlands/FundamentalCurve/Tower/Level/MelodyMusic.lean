module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Melody
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignOps

/-! # Unary alignment from generators -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Analysis.Langlands

open Pairing

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level)

open Forms HeckeLFunctions
open scoped CompactlySupported

attribute [local instance low] InnerProductSpace.complexToReal

variable [Points B.k] [L.CompactLaws] {H : Harmonic L.ground.K}
  (m : Metering (L.kit H))

variable [(L.game.xOrders L.score).Law]

theorem melody_closed (v : Pitch) :
    IsClosed {t : PSquare ℝ (Legs 1 H) | L.sings m {v} t (PSquare.trace t • L.cycleUnit v)} := by
  rw [← closure_subset_iff_isClosed]
  intro t ht
  apply Aligns.closed
  intro ε hε
  obtain ⟨u,hu,lt⟩ := Metric.mem_closure_iff.mp ht ε hε
  rw [dist_comm] at lt
  refine ⟨_,_,hu,lt.le,?_⟩
  change |PSquare.trace u • L.cycleUnit v - PSquare.trace t • L.cycleUnit v| ≤
    ε • L.octave {v}
  rw [← sub_smul (PSquare.trace u) _ (L.cycleUnit v), ← map_sub]
  exact L.unit_le_scale (by simp) ((PSquare.abs_trace_le _).trans (by simpa [dist_eq_norm] using lt.le))

theorem melody_square_closed (v : Pitch) :
    IsClosed {x : Legs 1 H | L.sings m {v} (PSquare.sq ℝ x) (‖x‖ ^ 2 • L.cycleUnit v)} := by
  simpa only [Set.preimage_ofPred_eq, PSquare.trace_sq] using
    (L.melody_closed m v).preimage (PSquare.continuous_sq ℝ)


variable {L m} {v : Pitch}

theorem Melody.tensor (h : L.Melody m v) (t : PSquare ℝ (Legs 1 H)) :
    L.sings m {v} t (PSquare.trace t • L.cycleUnit v) := by
  induction t with
  | closed => exact L.melody_closed m v
  | mul x y =>
    let a := (2 : ℝ)⁻¹ • (x+y)
    let b := (2 : ℝ)⁻¹ • (y-x)
    have e : PSquare.sq ℝ a - PSquare.sq ℝ b = PSquare.mul ℝ x y := by
      rw [PSquare.sq_sub_sq, show a-b=x by unfold a b; module, show a+b=y by unfold a b; module]
    rw [← e,map_sub,PSquare.trace_sq,PSquare.trace_sq,sub_smul _ _ (L.cycleUnit v)]
    exact Aligns.sub (h.square a) (h.square b)
  | add a b ha hb =>
    rw [map_add, add_smul _ _ (L.cycleUnit v)]
    exact Aligns.add ha hb

theorem Melody.music (h : L.Melody m v) (g : m.Valid) : L.Music m := by
  intro t p ht
  have hs := Aligns.aligned (h.tensor t)
  rw [ht] at hs
  obtain ⟨s,hv,p₁,p₂,h₁,h₂,e⟩ := forte_split p v
  have h' : L.sings m s 0 (L.tune v p) := by
    rw [e,map_sub, ← sub_self (0 : PSquare ℝ (Legs 1 H))]
    exact Aligns.sub (h.tune hv _ h₁) (h.tune hv _ h₂)
  have := (Aligns.aligned h').add hs g
  rw [tune_apply,sub_add_cancel,zero_add] at this
  exact this

theorem melody_of_dense
    (hs : Dense {x : H | L.sings m {v} ((2:ℝ) • PSquare.sq ℝ (Legs.once ℝ x))
      ((2 * ‖x‖^2) • L.cycleUnit v)})
    (hp : ∀ s, v ∈ s → ∀ p, L.Forte s p → ∀ ε : ℝ, 0 < ε →
      ∃ q, |q-p| ≤ ε • L.octave s ∧ L.sings m s 0 (L.tune v q)) :
    L.Melody m v where
  square x := by
    obtain ⟨x,rfl⟩ := (Legs.once ℝ).surjective x
    refine closure_minimal ?_ ((L.melody_square_closed m v).preimage (Legs.once ℝ).continuous)
      (hs x)
    intro x h
    change L.sings m {v} _ _
    change L.sings m {v} _ _ at h
    rw [LinearIsometryEquiv.norm_map, ← inv_smul_smul₀ (show (2:ℝ) ≠ 0 by norm_num) (PSquare.sq ℝ _)]
    have h' := Aligns.qsmul h ((2:ℚ)⁻¹)
    push_cast at h'
    have e : (2:ℝ)⁻¹ • ((2 * ‖x‖^2) • L.cycleUnit v) = ‖x‖^2 • L.cycleUnit v := by module
    rw [← e]
    exact h'
  tune {s} hv p h := by
    apply Aligns.closed
    intro ε hε
    obtain ⟨q,hq,hq'⟩ := hp s hv p h (ε / (1 + s.card)) (by positivity)
    refine ⟨_,_,hq',by simpa using hε.le,?_⟩
    have he := tune_bound hq hv
    rw [map_sub,div_mul_cancel₀ _ (by positivity)] at he
    exact he

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
