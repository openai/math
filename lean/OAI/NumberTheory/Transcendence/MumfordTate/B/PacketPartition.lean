module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketDeviation
public import Mathlib.NumberTheory.Padics.Hensel

/-!
# Partition into strips

At growing depths, a collection of torsion labels with a fixed-power
Galois symmetry can be partitioned into evenly spaced strips.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Filter

variable {p : ℕ} [hp : Fact p.Prime]

open Polynomial in
lemma near_move (r : ℕ) (x y : ℤ_[p]) (h : ‖y‖ < ‖x‖ * ‖(r:ℤ_[p])‖^2) :
    ∃ u : ℤ_[p]ˣ, u.val^r * x = x + y := by
  have hy := h.trans_le (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _)))
  obtain ⟨z, rfl⟩ : x ∣ y := by
    apply (ValuationRing.dvd_total x y).resolve_right
    rintro ⟨a, rfl⟩
    rw [norm_mul] at hy
    exact hy.not_ge (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _))
  rw [norm_mul] at h
  have hz := lt_of_mul_lt_mul_left h (norm_nonneg _)
  obtain ⟨u, eq, hu, _⟩ := hensels_lemma (F := (X^r-C (1+z))) (a := (1:ℤ_[p]))
    (by simpa [derivative_X_pow])
  replace hu : ‖u + -1‖ < ‖(-1:ℤ_[p])‖ := by
    simpa [sub_eq_add_neg] using hu.trans_le (PadicInt.norm_le_one _)
  obtain ⟨u,rfl⟩ : IsUnit u :=
    PadicInt.isUnit_iff.mpr (by simpa using PadicInt.norm_eq_of_norm_add_lt_right hu)
  simp [sub_eq_zero] at eq
  exact ⟨u, by rw [eq]; ring⟩

lemma product_int (x : ℤ) (hx : x ≠ 0) :
    1 ≤ ‖(x:ℤ_[p])‖ * ‖(x:ℂ)‖ := by
  have hp' := hp.out.pos
  have he := PadicInt.norm_eq_zpow_neg_valuation (show (x:ℤ_[p]) ≠ 0 by exact_mod_cast hx)
  rw [he, zpow_neg, zpow_natCast, le_inv_mul_iff₀ (by positivity), mul_one,
    ← Nat.cast_pow]
  apply Deviation.level_le hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact PadicInt.norm_int_le_pow_iff_dvd.mp he.le

open scoped Topology

lemma tends_decay :
    Tendsto (fun n : ℕ => Real.exp (-(n:ℝ)/4)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const (by norm_num))

lemma offset_room {c : ℤ_[p]} {α : ℂ} {D : ℝ} {r : ℕ} (hr : 0 < r) (j : ℕ) :
    ∀ᶠ m in atTop, ∀ d : Offset c α D m,
      ‖(p:ℤ_[p])^(m-j)‖ < ‖(d.x:ℤ_[p])‖ * ‖(r:ℤ_[p])‖^2 := by
  have hp' := hp.out.pos
  have : 0 < ‖(r:ℤ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast hr.ne')
  filter_upwards [tends_decay.eventually
      (gt_mem_nhds (show 0 < ‖(r:ℤ_[p])‖^2/(p:ℝ)^j by positivity)),
    eventually_ge_atTop j] with m hm hm' d
  have hx : d.x ≠ 0 := by
    suffices (d.x:ℚ) ≠ 0 by exact_mod_cast this
    rw [← d.den_u]
    exact mul_ne_zero (by positivity) d.ne
  suffices ‖(p:ℤ_[p])^(m-j)‖ * ‖(d.x:ℂ)‖ < ‖(r:ℤ_[p])‖^2 by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (d.x:ℂ))
    refine this.trans_le ?_
    rw [mul_right_comm]
    exact le_mul_of_one_le_left (sq_nonneg _) (product_int _ hx)
  rw [show (d.x:ℂ) = p^(m-j) * p^j * (d.u:ℂ) by
    rw [← pow_add, Nat.sub_add_cancel hm']
    exact_mod_cast d.den_u.symm]
  rw [norm_pow, PadicInt.norm_p, inv_pow, norm_mul, norm_mul, norm_pow,
    norm_pow, Complex.norm_natCast, mul_assoc ((p:ℝ)^(m-j)),
    inv_mul_cancel_left₀ (by positivity), mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp (d.tiny_u.trans_lt hm)

/-- Extract uniform finite batches along an axis, without fixing the
underlying set on the other axis. -/
lemma batches {A B Z S : Type} [Finite S] [Finite A] (b : B) (label : S → Z)
    (g : B × A ≃ Z)
    (step : ∀ a i, Nonempty ({s // label s = g (b,a)} ≃ {s // label s = g (i,a)})) :
    ∃ (n : ℕ) (e : Fin n × B ≃ S),
      ∀ j, ∃ a, ∀ i, label (e (j,i)) = g (i,a) := by
  let Fiber z := {s // label s = z}
  let E a i := Classical.choice (step a i)
  let I := (a : A) × Fiber (g (b,a))
  let f : I × B → S := fun (j,i) => (E j.1 i j.2).1
  have hf (j : I) i : label (f (j,i)) = g (i,j.1) := (E j.1 i j.2).2
  have hinj : Function.Injective f := by
    rintro ⟨⟨a,s⟩,i⟩ ⟨⟨a',s'⟩,i'⟩ he
    have := congrArg label he
    rw [hf, hf, g.injective.eq_iff, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    have := (E a i).injective (a₁ := s) (a₂ := s') (Subtype.ext he)
    rw [this]
  have hsur : Function.Surjective f := by
    intro s
    obtain ⟨⟨i,a⟩, he⟩ := g.surjective (label s)
    obtain ⟨x,hx⟩ := (E a i).surjective ⟨s,he.symm⟩
    exact ⟨(⟨a,x⟩,i), congrArg Subtype.val hx⟩
  let e := (Finite.equivFin I).symm
  exact ⟨_, (Equiv.prodCongr e (Equiv.refl _)).trans
    (Equiv.ofBijective f ⟨hinj, hsur⟩), fun j => ⟨_, hf (e j)⟩⟩

variable {r m : ℕ}

lemma fibers_equiv {S : Type} (x : ℤ) (y : S → ZMod (p^m))
    (shape : ∀ s, ∃ u : ℤ_[p]ˣ, y s = PadicInt.toZModPow m u.val * x)
    (perm : ∀ u : ℤ_[p]ˣ, ∃ τ : Equiv.Perm S,
      ∀ s, y (τ s) = PadicInt.toZModPow m u.val ^ r * y s)
    (z : ZMod (p^m)) (t : ℤ_[p]) (ht : ‖t‖ < ‖(x:ℤ_[p])‖ * ‖(r:ℤ_[p])‖^2) :
    Nonempty ({s // y s = z} ≃ {s // y s = z + PadicInt.toZModPow m t}) := by
  have mk (z z' : ZMod (p^m)) (t : ℤ_[p])
      (ht : ‖t‖ < ‖(x:ℤ_[p])‖ * ‖(r:ℤ_[p])‖^2)
      (he : z + PadicInt.toZModPow m t = z') :
      Nonempty ({s // y s = z} ↪ {s // y s = z'}) := by
    cases isEmpty_or_nonempty {s // y s = z} with
    | inl h => exact ⟨⟨isEmptyElim, isEmptyElim⟩⟩
    | inr h =>
      obtain ⟨s, hs⟩ := h.some
      obtain ⟨u, hu⟩ := shape s
      obtain ⟨v, hv⟩ := near_move r (u.val * (x:ℤ_[p])) t (by simpa [PadicInt.norm_units])
      obtain ⟨τ,hτ⟩ := perm v
      refine ⟨⟨fun i => ⟨τ i.val, ?_⟩, fun _ _ h => Subtype.ext (τ.injective (congrArg Subtype.val h))⟩⟩
      rw [hτ, i.prop, ← he, ← hs, hu]
      simpa using congrArg (PadicInt.toZModPow m) hv
  exact (mk _ _ t ht rfl).some.antisymm (mk _ _ (-t) (by simpa) (by simp)).some

@[expose] def Strips {S : Type} (k : ℕ) (z : S → ℚ) : Prop :=
  ∃ (n : ℕ) (e : Fin n × Fin k ≃ S), ∀ i, ∃ a, ∀ j,
    z (e (i,j)) = a + j.val/(k:ℚ)

lemma strips_of_room {S : Type} [Finite S] (x : ℤ) (y : S → ZMod (p^m))
    (shape : ∀ s, ∃ u : ℤ_[p]ˣ, y s = PadicInt.toZModPow m u.val * x)
    (perm : ∀ u : ℤ_[p]ˣ, ∃ τ : Equiv.Perm S,
      ∀ s, y (τ s) = PadicInt.toZModPow m u.val ^ r * y s)
    (j : ℕ) (hj : j ≤ m)
    (room : ‖(p:ℤ_[p])^(m-j)‖ < ‖(x:ℤ_[p])‖ * ‖(r:ℤ_[p])‖^2) :
    Strips (p^j) (fun s => (y s).val/(p:ℚ)^m) := by
  let f : Fin (p^m) ≃ ZMod (p^m) :=
    { toFun := fun i => (i.val : ZMod _)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  let g : Fin (p^j) × Fin (p^(m-j)) ≃ ZMod (p^m) :=
    (finProdFinEquiv.trans (finCongr (by rw [← pow_add]; congr 1; omega))).trans f
  have gv (i a) : (g (i,a)).val = a.val + p^(m-j) * i.val := by
    change ((f.symm (f _)).val) = _
    rw [Equiv.symm_apply_apply]
    exact finProdFinEquiv_apply_val _
  have ge (i a) : g (i,a) = a.val + (p : ZMod (p^m))^(m-j) * i.val := by
    simpa using congrArg (Nat.cast (R := ZMod (p^m))) (gv i a)
  obtain ⟨n,e,he⟩ := batches 0 y g (fun a i => by
    have he : g (i,a) = g (0,a) + PadicInt.toZModPow m ((p:ℤ_[p])^(m-j) * (i.val:ℤ_[p])) := by
      simp [ge]
    rw [he]
    apply fibers_equiv x y shape perm
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) room)
  refine ⟨n,e,fun i => ?_⟩
  obtain ⟨a, ha⟩ := he i
  refine ⟨a.val/(p:ℚ)^m, fun b => ?_⟩
  dsimp only
  rw [ha, gv]
  push_cast
  rw [add_div]
  congr 1
  have := hp.out.pos
  rw [show (p:ℚ)^m = p^(m-j) * p^j by rw [← pow_add, Nat.sub_add_cancel hj]]
  field_simp

end OAI.NumberTheory.Transcendence.MumfordTate.B
