module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.PortCalc

import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Pulling admissibility back along an embedding (including unequal normalizations)
-/

public section
namespace OAI.NumberTheory.Langlands.Porthole.Emb

open CategoryTheory.Langlands

open Law
open scoped Ac

variable {A C D : Ac.{0}} [Tensor A] [Abel C] [Measured C] [Abel D] [Measured D]
  {F : AF A C} {G : AF A D} {p : Porthole F} {q : Porthole G}
  (s : p.Emb q) {x y : A}

lemma weight_rk (g : Mor (F x) (F y)) :
    (p.W / q.W) * (len D).rk (s.map g) = (len C).rk g := by
  have k : s.sb (⊤ : Sb (F x)) = ⊤ := s.app_top
  rw [Length.rk, Length.rk, ← Mor.push_top, ← k, ← s.push, Mor.push_top,
    div_mul_eq_mul_div, mul_div_assoc]
  erw [s.asSpec.size, mul_div_cancel₀ _ p.pos.ne']

include s in
lemma weight_len (x : A) :
    (p.W / q.W) * len D (G x) = len C (F x) := by
  rw [q.len_val, p.len_val, ← s.asSpec.rank_eq, ← mul_assoc, div_mul_cancel₀ _ q.pos.ne']

variable {N : Ac.{0}} [Tensor N] (r : TFun N A) {n : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
lemma map_trial (g : Fin n → Mor (F x) (F y)) (t : Fmt N (Fin n)) :
    s.map (p.active.trial r g t) = q.active.trial r (fun i => s.map (g i)) t := by
  unfold Active.trial
  change (AddMonoidHom.mk' s.map s.hom.mapWire_add) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  simp [map_seq,map_wr,map_map]

variable {r} [Abel N] [Measured N] [TensorMeasured N]

/-- Scaling by the source length of another admissible port, by continuity
and tensoring by the spectator source object on actual ports. -/
private theorem scale_source {v : PortVal N (Fin n)} {u : PortVal N (Fin 0)}
    (hv : v.Admissible) (hu : u.Admissible) : (u.1 • v).Admissible := by
  refine closure_minimal ?_ (PortVal.isClosed_admissible.preimage
    (continuous_fst.smul (continuous_const (y := v)))) hu
  rintro _ ⟨p,rfl⟩
  change (len N p.src • v).Admissible
  refine closure_minimal ?_ (PortVal.isClosed_admissible.preimage
    ((continuous_const (y := len N p.src)).smul continuous_id)) hv
  rintro _ ⟨b,rfl⟩
  change (len N p.src • b.portVal (tensorBi N)).Admissible
  rw [← portVal_scales b (T := tensorBi N) (tLeft_scales p.src)
    ⟨fun _ _ => tAssoc .., fun f g => tAssoc_nat (aid _) f g⟩]
  exact admissible_portVal _

include s in
lemma reflectRote (h : q.active.Rote r)
    (rich : ∀ t, 0 ≤ t → ∃ x, q.rank x = t) : p.active.Rote r := by
  intro x n g
  let v : PortVal N (Fin n) := (len D (G x), len D (G x), fun t =>
    (len D).rk (q.active.trial r (fun i => s.map (g i)) t))
  have a : v.Admissible := h _ _
  have e : (p.W / q.W) • v =
       (len C (F x), len C (F x), fun t => (len C).rk (p.active.trial r g t)) := by
    refine PortVal.ext (s.weight_len _) (s.weight_len _) (fun t => ?_)
    change p.W / q.W * (len D).rk (q.active.trial r _ t) = _
    rw [← s.map_trial, s.weight_rk]
  obtain ⟨b,hb⟩ := rich (p.W / q.W / q.W)
    (div_nonneg (div_nonneg p.pos.le q.pos.le) q.pos.le)
  have t : (len D (G b) • v).Admissible :=
    scale_source (u := (_, _, _)) a (h (x := b) 0 (fun _ => 0))
  rw [q.len_val, hb, mul_div_cancel₀ _ q.pos.ne', e] at t
  exact t

end OAI.NumberTheory.Langlands.Porthole.Emb
