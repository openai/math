module

public import OAI.Probability.Langlands.Amal.Stock
public import OAI.Probability.Langlands.Amal.Witness
public import OAI.Probability.Langlands.Amal.Casting

/-!
# Projectors from probes
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open scoped NumberTheory.Langlands.Ac
namespace Stock

open NumberTheory.Langlands

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
local notation "K" => Cube S A


variable {W : World A} (s : Stock Λ W)
variable {E : Set (Cube (Slots Λ ℕ) A)} (w : Witness E)

open Filter
open scoped Topology

abbrev post := s.col.obj ⊗ₒ w.D

theorem post_norm : len A (s.post w) = 1 := by
  have h : len A s.col.obj = 1 := s.iid.norm
  simp [post,h,w.norm]

def bolt (i : Shot) : Arr Rtr (s.post w) (s.post w) :=
  s.rest.fold (Slots.project 0) (w.wave i)

private theorem bolt_seq (i j : Shot) :
    s.bolt w i ≫ₐ s.bolt w j =
      s.rest.fold (Slots.project 0) (w.wave i ≫ₐ w.wave j) :=
  ((s.rest.foldAF _).map_seq ..).symm

theorem bolt_comm (i j : Shot) : s.bolt w i ≫ₐ s.bolt w j = s.bolt w j ≫ₐ s.bolt w i := by
  rw [bolt_seq,bolt_seq,w.wave_comm]

abbrev left := s.row.obj ⊗ₒ s.post w
abbrev right := s.pin.obj ⊗ₒ W.j (s.post w)

def a (i : Shot) : Mor (s.left w) (s.left w) :=
  s.row.eval (.id A) (s.bolt w i)

def b (i : Shot) : Mor (s.right w) (s.right w) :=
  s.pin.eval W.j (s.bolt w i)

structure Points where
  p : Mor (s.left w) (s.left w)
  q : Mor (s.right w) (s.right w)
  ha (k : ℕ) : Aim late (fun m => s.a w (k,m)) p
  hb (k : ℕ) : Aim late (fun m => s.b w (k,m)) q

private theorem diag {f : Moment → Moment → ℝ} {x}
    (h : Tendsto (fun z => f z.1 z.2) (late ×ˢ late) (𝓝 x)) :
    Tendsto (fun i => f i i) late (𝓝 x) :=
  h.comp (tendsto_id.prodMk tendsto_id)

private theorem targets {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] {Y : C}
    (t : ℕ → Moment → Mor Y Y) (v : ℝ)
    (c : ∀ k l m n, t k m ≫ₐ t l n = t l n ≫ₐ t k m)
    (one : ∀ k, Tendsto (fun m => (len C).rk (t k m)) late (𝓝 v))
    (two : ∀ k l, Tendsto (fun z => (len C).rk (t k z.1 ≫ₐ t l z.2))
      (late ×ˢ late) (𝓝 v)) :
    ∃ p, ∀ k, Aim late (t k) p := by
  have ex k := Aim.exists_aim (c k k) (one k) (two k k)
  obtain ⟨p,hp⟩ := ex 0
  refine ⟨p,fun k => ?_⟩
  obtain ⟨q,hq⟩ := ex k
  have e := hp.agree hq (one 0) (one k)
    (diag (f := fun i j => (len C).rk (t 0 i ≫ₐ t k j)) (two 0 k)) (fun m => c 0 k m m)
  rw [e]; exact hq

variable (ν : Spectrum s.paper)

include ν in
private theorem build (V : World A) [LengthComplete V.B] (T : Env Rtr V.B)
    (h : ∀ f : Arr Rtr (s.post w) (s.post w), T.rk V f = s.row.rk (.self A) f) :
    ∃ p, ∀ k : ℕ, Aim late (fun m => T.eval V.j (s.bolt w (k,m))) p := by
  let t := fun k m => T.eval V.j (s.bolt w (k,m))
  have c (k l m n) : t k m ≫ₐ t l n = t l n ≫ₐ t k m := by
    dsimp only [t]; rw [← Env.eval_seq,← Env.eval_seq,s.bolt_comm]
  let r := (len V.B).rk (X := T.obj ⊗ₒ V.j (s.post w)) (Y := T.obj ⊗ₒ V.j (s.post w))
  have one k : Tendsto (fun m => r (t k m)) late (𝓝 (ν.μ.real E)) := by
    refine ((w.beacon_base k).capture ν (W := W) rfl s.fixed_mass).congr (fun m => ?_)
    change _ = T.rk V (s.bolt ..)
    rw [h,bolt,s.rk_fold]
  have two k l :
      Tendsto (fun z => r (t k z.1 ≫ₐ t l z.2)) (late ×ˢ late) (𝓝 (ν.μ.real E)) := by
    refine ((w.beacon_base k).both (w.beacon_base l) ν (W := W) rfl s.fixed_mass).congr
      (fun z => ?_)
    dsimp only [t]
    rw [← Env.eval_seq]
    change _ = T.rk V _
    rw [h,bolt_seq,s.rk_fold]
  exact targets _ _ c one two

include ν in
theorem points [LengthComplete A] [LengthComplete W.B] : Nonempty (s.Points w) := by
  obtain ⟨p,h⟩ := s.build w ν (.self A) s.row (fun _ => rfl)
  obtain ⟨q,k⟩ := s.build w ν W s.pin (fun f => (s.replica f).symm)
  exact ⟨p,q,h,k⟩

end Stock
end OAI.Probability.Langlands.Amal
