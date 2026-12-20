module
public import OAI.NumberTheory.RankCircuits.EC.Reserve
public import OAI.NumberTheory.RankCircuits.EC.Height

/-!
# Arithmetic postage

`stamp` in theorem names: cheap and a unit at tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

open Real

variable {E : Env} (J : Job E)

def postage (t : ℝ) : Divisor J.K :=
  Divisor.arch t + (J.k^4) • J.reserve

structure Stamp (t : ℝ) (x : J.K) : Prop where
  cost : (J.postage t).Cost x
  ne : x ≠ 0
  unit : ∀ {p}, J.Test p → ∀ e : FinEmb J.K p, ‖e x‖ = 1

lemma arch_le_postage (t) : Divisor.arch t ≤ J.postage t :=
  le_add_of_nonneg_right (nsmul_nonneg J.reserve_nonneg _)

lemma postage_nonneg {t} (ht : 0 ≤ t) : 0 ≤ J.postage t := by
  rw [← map_zero Divisor.arch]
  exact (Divisor.arch_mono ht).trans (J.arch_le_postage t)

lemma postage_mono : Monotone J.postage :=
  fun _ _ h ↦ add_le_add (Divisor.arch_mono h) le_rfl

lemma postage_deg (t) : (J.postage t).deg ≤ t + (J.k:ℝ)^7 := by
  have e := map_nsmul Divisor.degree (J.k^4) J.reserve
  simp only [Divisor.degree_apply,nsmul_eq_mul,Nat.cast_pow] at e
  rw [postage,Divisor.deg_add,Divisor.deg_arch,e]
  rw [add_le_add_iff_left]
  have e : J.reserve.deg ≤ 3 * (E.C:ℝ)^2 := by
    nlinarith [show (1:ℝ) ≤ E.C by exact_mod_cast E.C_pos, J.reserve_deg]
  mist only [e,J.large,J.k_large]

lemma postage_arch (t) (e : Arch J.K) :
    (J.postage t) (.arch e) = t + (J.k:ℝ)^4 := by simp [postage,J.reserve_arch,nsmul_eq_mul]

lemma postage_fin (t) {p} (e : FinEmb J.K p) :
    (J.postage t) (.fin ⟨p,e⟩) = if p ∈ E.bad then (J.k:ℝ)^4 * (2 * log p.val) else 0 := by
  simp [postage,J.reserve_fin,nsmul_eq_mul]

lemma loss_arch (t) (v : Place J.K) :
    (J.world v).loss (exp t) = exp ((Divisor.arch t) v) := by
  rcases v with e | ⟨p,e⟩ <;> simp [world]

lemma postage_coin (t) (v : Place J.K) :
    (J.world v).loss (exp t) * J.coin (J.world v) ^ 100 ≤ exp ((J.postage t) v) := by
  rw [postage,J.loss_arch,Divisor.add_apply,exp_add]
  gcongr
  exact (J.coin_pow _).trans (by rw [←Nat.cast_pow]; exact J.reserve_allow v _)

lemma postage_cost {t} {x : J.K}
    (h : ∀ w : World, w.v (J.incl x) ≤ w.loss (exp t) * J.coin w ^ 100) :
    (J.postage t).Cost x := by
  intro v
  rw [← J.world_v]
  exact (h _).trans (J.postage_coin t v)

lemma stamp {t} {x : J.K} (ne : J.incl x ≠ 0)
    (h : ∀ w : World, w.v (J.incl x) ≤ w.loss (exp t) * J.coin w ^ 100)
    (u : ∀ {p}, J.Test p → ∀ e : ℂ ≃+* Cp p, (World.fin e).v (J.incl x) = 1) :
    J.Stamp t x where
  cost := J.postage_cost h
  ne := (map_ne_zero J.incl).mp ne
  unit hp e := by rw [← J.fin_incl e]; exact u hp (J.fin e)

variable {J} {t} {x : J.K}

lemma Stamp.mono (h : J.Stamp t x) {s} (e : t ≤ s) : J.Stamp s x :=
  ⟨h.cost.mono (J.postage_mono e), h.ne, h.unit⟩

lemma Stamp.ht_le (h : J.Stamp t x) (e : 0 ≤ t) : ht x ≤ t + (J.k:ℝ)^7 :=
  (h.cost.ht_le (J.postage_nonneg e)).trans (J.postage_deg t)

lemma Stamp.gal (h : J.Stamp t x) (g : J.Gal) : J.Stamp t (g x) := by
  refine ⟨?_,(map_ne_zero g).mpr h.ne,fun hp e ↦ h.unit hp (e.comp g.toRingHom)⟩
  rintro (e|⟨p,e⟩)
  · rw [J.postage_arch, ← J.postage_arch t (e.comp g.toRingHom)]
    exact h.cost (.arch (e.comp g.toRingHom))
  · rw [J.postage_fin, ← J.postage_fin t (e.comp g.toRingHom)]
    exact h.cost (.fin ⟨_,e.comp g.toRingHom⟩)

end OAI.NumberTheory.RankCircuits.EC.Job
