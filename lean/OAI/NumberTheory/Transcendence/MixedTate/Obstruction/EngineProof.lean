module

public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.EngineNetwork
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! # Arithmetic transfer with midpoint relay

We transfer in raw coordinates. Choose the powered readout matrices
using roots of unity, then extend the resulting envelope membership
to arbitrary matrices by Zariski closure. At good conjugates the
two signs are simultaneously approximated by cheap packets; encoding
them with the conjugated (hence still cyclotomic) readouts reaches the
discounted packet in raw format. In particular this uses the branch
prices at the two *different* station layouts.

Now the actual readout gives a vector with noisy-successful lift,
contradicting the lift criterion.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor Real
open scoped Classical

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine.Scene

open Dual MvPolynomial

abbrev incl : qbar →+* ℂ := qbar.val.toRingHom

variable (c : Scene) (M : c.Switch)

def Cyclo (X : c.Slot → qbar) : Prop := ∀ i, IsOfFinOrder (X i)

section
variable {c} {X : c.Slot → qbar}

lemma Cyclo.map (hx : c.Cyclo X) {K : Type} [Field K]
    (σ : qbar →+* K) (i) : IsOfFinOrder (σ (X i)) := by
  obtain ⟨n,hn,h⟩ := (hx i).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn, by rw [← map_pow, h, map_one]⟩

lemma Cyclo.int (hx : c.Cyclo X) (i) : IsIntegral ℤ (c.ink X i) :=
  ((IsIntegral.prod _ (fun _ _ => isIntegral_root (hx _))).mul
    (IsIntegral.prod _ (fun _ _ => isIntegral_root (hx _)))).mul
      (IsIntegral.prod _ (fun _ _ => isIntegral_root (hx _)))

lemma Cyclo.bound (hx : c.Cyclo X) (σ : qbar →+* ℂ) (i) :
    ‖σ (c.ink X i)‖ ≤ 1 := by
  rw [c.map_ink]
  simpa using c.ink_bound zero_le_one (X := σ ∘ X)
    (fun i => (hx.map σ i).norm_eq_one.le) i

end

lemma height_encode (t : c.Pair) {X : c.Slot → qbar} (hx : c.Cyclo X) :
    Arith.affineHeight (c.encode t.A X) ≤ c.p * t.H := by
  unfold encode
  apply (Arith.affineHeight_mul_le (Set.finite_range _) (Set.finite_range _)).trans
  rw [show c.p * t.H = (∑ _ : Fin c.p, t.H) + 0 by simp]
  apply add_le_add
  · exact (Arith.affineHeight_prod_le (x := fun l i => t.A (c.path l i))
      (fun _ _ => Set.finite_range _)).trans
      (Finset.sum_le_sum fun _ _ =>
        (Arith.affineHeight_comp_le (Set.finite_range _) _).trans t.height)
  · exact Arith.affineHeight_le_of_integral le_rfl (fun _ => hx.int _)
      (fun σ i => by rw [exp_zero]; exact hx.bound _ _)

lemma discounted_atoms {X : c.Slot → qbar} (hx : c.Cyclo X)
    (a : Bool × c.In → qbar)
    (ha : ∀ s, Atom (TP (c.layout s)) (c.N ^ 3) c.cheap (fun i => a (s,i))) :
    c.encode (incl ∘ a) (incl ∘ X) ∈ Lift.discounted (c.volume M) (c.matrix M) c.B := by
  refine subset_zcl _ ⟨c.encode a X, ⟨?_, ?_, ?_⟩, funext (c.map_encode incl a X)⟩
  · intro i
    exact (IsIntegral.prod _ (fun _ _ => (ha _).integral _)).mul (hx.int _)
  · intro σ i
    rw [encode, map_mul, map_prod, norm_mul, norm_prod]
    calc
      _ ≤ (∏ _ : Fin c.p, (2 : ℝ) ^ (c.N ^ 3)) * 1 :=
        mul_le_mul (Finset.prod_le_prod₀ (by intros; positivity)
          (fun _ _ => (ha _).house _ _)) (hx.bound σ _) (norm_nonneg _)
            (by positivity)
      _ ≤ _ := by
        rw [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← rpow_mul_natCast (by norm_num), c.cast_p, ← pow_add]
        exact rpow_le_rpow_of_exponent_le (by norm_num) (c.pmono (by decide))
  · intro σ
    rw [show σ ∘ c.encode a X = _ from funext (c.map_encode σ a X)]
    exact c.discounted_tp M (c.priced_encode (fun s => (ha s).cheap σ) _)

def joint {I K : Type} (a b : I → K) : Bool × I → K
  | (false,i) => a i
  | (true,i) => b i

lemma joint_zcl {I : Type} {S T : Set (I → ℂ)}
    {a b : I → ℂ} (ha : a ∈ zcl S) (hb : b ∈ zcl T) :
    joint a b ∈ zcl {v | ∃ x ∈ S, ∃ y ∈ T, joint x y = v} := by
  let Z := {v | ∃ x ∈ S, ∃ y ∈ T, joint x y = v}
  have h (x) (hx : x ∈ S) : joint x b ∈ zcl Z := by
    have e (y) : joint x y = eval y ∘ joint (C ∘ x) MvPolynomial.X := by
      funext i; rcases i with ⟨(_|_),i⟩ <;> simp [joint]
    rw [e]
    exact mapsTo_zcl_of_polynomial _
      (T := Z) (fun y hy => ⟨x,hx,y,hy,e y⟩) hb
  have e (x) : joint x b = eval x ∘ joint MvPolynomial.X (C ∘ b) := by
    funext i; rcases i with ⟨(_|_),i⟩ <;> simp [joint]
  rw [e, ← zcl_idem]
  refine mapsTo_zcl_of_polynomial _ (T := zcl Z) ?_ ha
  intro x hx
  have hm := h x hx
  rw [e] at hm
  exact hm

lemma discounted_packet {X : c.Slot → qbar} (hx : c.Cyclo X)
    (A : Bool × c.In → ℂ)
    (ha : ∀ s, (fun i => A (s,i)) ∈ packet (c.layout s) (c.N ^ 3) c.cheap) :
    c.encode A (incl ∘ X) ∈ Lift.discounted (c.volume M) (c.matrix M) c.B := by
  let P : c.Raw → MvPolynomial (Bool × c.In) ℂ :=
    c.encode MvPolynomial.X (C ∘ (incl ∘ X))
  have e (v) : c.encode v (incl ∘ X) = eval v ∘ P := by
    funext i
    simp [P, map_encode, Function.comp_def]
  have he : A = joint (fun i => A (false,i)) (fun i => A (true,i)) := by
    funext i; rcases i with ⟨(_|_),i⟩ <;> rfl
  rw [he, e, Lift.discounted, ← zcl_idem]
  exact mapsTo_zcl_of_polynomial P (by
    rintro _ ⟨_, ⟨a,ha,rfl⟩, _, ⟨b,hb,rfl⟩,rfl⟩
    have h := c.discounted_atoms M hx (joint a b) (by rintro (_|_); exact ha; exact hb)
    rw [e, show incl ∘ joint a b = joint (incl ∘ a) (incl ∘ b) by
      funext i; rcases i with ⟨(_|_),i⟩ <;> rfl] at h
    exact h) (joint_zcl (ha false) (ha true))

variable (t : c.Pair)

lemma save_Q : 0 ≤ t.Q :=
  nonneg_of_mul_nonneg_right
    ((mul_nonneg (pow_nonneg c.pos.le _) (zero_le_one.trans t.one_H)).trans
      t.save_budget) t.δ_pos

lemma economical {X : c.Slot → qbar} (hx : c.Cyclo X) :
    Lift.Economical (c.volume M) (c.matrix M) c.B (c.p * t.H) t.δ (t.Q / 2)
      (c.encode t.A X) where
  height := c.height_encode t hx
  close := by
    refine t.cheap.mono le_rfl ?_
    intro g h
    choose Y hy he using h
    let σ := incl.comp g.toRingEquiv.toRingHom
    refine ⟨c.encode (Function.uncurry Y) (σ ∘ X), ?_, ?_⟩
    · exact c.discounted_packet M (X := g ∘ X)
        (hx.map g.toRingEquiv.toRingHom) _ hy
    · intro i
      change ‖σ (c.encode t.A X i) - _‖ ≤ _
      rw [map_encode]
      refine c.encode_err t.one_H
        (t.save_budget.trans (mul_le_of_le_one_left (c.save_Q t) t.δ_le))
        (t.house g) ?_ (fun _ => he _ _) _
      intro j
      exact (hx.map σ j).norm_eq_one.le.trans
        (one_le_rpow (by norm_num) (zero_le_one.trans t.one_H))

theorem envelope (X : c.Slot → ℂ) :
    c.encode (incl ∘ t.A) X ∈ Lift.envelope
      (c.volume M) (c.matrix M) c.B (c.p * t.H) t.δ (t.Q / 2) := by
  let P : c.Raw → MvPolynomial c.Slot qbar :=
    c.encode (C ∘ t.A) MvPolynomial.X
  have e : c.encode (incl ∘ t.A) X = eval₂Hom incl X ∘ P := by
    funext i
    simp only [P, Function.comp_apply, map_encode]
    simp [Function.comp_def]
  rw [e, Lift.envelope]
  refine mem_zcl_of_map_grid incl P _ (fun _ => infinite_roots _) ?_ X
  intro x hx
  refine ⟨c.encode t.A x, c.economical M t hx, ?_⟩
  funext i
  refine congrArg incl (show c.encode t.A x i = eval x (P i) from ?_)
  simp [P, map_encode, Function.comp_def]

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine.Scene

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine

theorem Impossibility.assemblyStep (h : Relay.Principle) [Lift.Criterion] :
    Impossibility := by
  intro c t
  obtain ⟨M⟩ := c.switch h
  obtain ⟨X,hx⟩ := c.noisy M t
  refine Lift.Criterion.obstruction (c.bounded M) ?_
    (div_nonneg (c.save_Q t) (by norm_num)) ?_ (c.envelope M t X) hx
  · rw [c.cast_p]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ c.one) t.one_H
  · rw [c.cast_p, Scene.B, ← pow_mul, ← mul_assoc, ← pow_add]
    have he := c.absorb (x := 2) (by norm_num) (show 1000*6+30 < 10000 by decide)
    rw [mul_comm (_ / _), ← mul_div_assoc, le_div_iff₀ (by norm_num),
      mul_comm _ 2, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he (zero_le_one.trans t.one_H)).trans t.save_budget

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine
