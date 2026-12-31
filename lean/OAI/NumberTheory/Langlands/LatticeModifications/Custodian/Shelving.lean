module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Criterion for shelving; cover law

The tail condition follows from a robust leak selector.
The cover law on registers doesn't require finiteness of the whole site set.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open Pillar (Studio Orchard addC Cash)
open scoped Ac Topology

lemma drop_eq_gap {h : Studio} {V : h.N} (A B : h.g.Cut V) :
    Pillar.drop (h := h) A B = gap A B :=
  (gap_eq A B).symm

variable {I : Type} {U : UFrame I} {σ : Type} {O : Orchard σ}

section
variable {H : I → Studio} {X : Pillar.Wire H} {c : Cash U} {x : σ → ℝ} {D : WithTop ℝ}
  {S : O.Fee → ∀ i, (H i).g.Cut (X i)}

lemma shelving
    (cover : ∀ {n : ℕ} (_ : 0 < n) (a : Fin n → O.Fee) b,
      (∀ j, O.Tick D x (a j)) → O.Tick D x b → (∀ s, ∃ j, b s ≤ a j s) →
        c.pays (fun i => gap (Finset.univ.inf fun j => S (a j) i) (S b i)) 0)
    (strip : ∀ {a h}, O.Tick D x a → O.Tick D x (addC a h) → O.weak x a → 0 < h →
        c.pays (fun i => gap (S a i) (S (addC a h) i)) (h * O.gross x))
    (leak : ∀ {a b r}, O.Tick D x a → O.Tick D x b → a ≤ b →
        (∀ᶠ y in 𝓝 x, O.leak y a b r) → c.max r (fun i => gap (S a i) (S b i))) :
    Pillar.Shelved H (O.native.yard D D) c x (X := X) S where
  anti a b ta tb le := by
    have h := cover (n := 1) (by decide) (fun _ => b) a (fun _ => tb) ta
      (fun s => ⟨0, le s⟩)
    unfold Pillar.loss
    simp_rw [drop_eq_gap]
    simpa using h
  cover hn a b ha hb e := by
    simp_rw [drop_eq_gap]
    exact cover hn a b ha hb e
  strip a h hh p := by
    unfold Pillar.loss
    simp_rw [drop_eq_gap]
    exact strip p.tick p.tick' p.strip hh
  tail a W F r hw room t ε he := by
    change O.Fee at a F
    change O.Tail x a F r at t
    obtain ⟨δ, hd, lt⟩ := t.leaks ε he
    obtain ⟨n, hn⟩ := exists_nat_gt (W / δ)
    filter_upwards [eventually_ge_atTop n] with m hm
    intro k hk h b
    change O.Fee at b
    have hm' : 0 < (m : ℝ) := by exact_mod_cast k.zero_le.trans_lt hk
    have hh : 0 < h := div_pos hw hm'
    have hs : h < δ := (div_lt_iff₀ hm').mpr ((div_lt_iff₀' hd).mp
      (hn.trans_le (by exact_mod_cast hm)))
    have fits : k * h + h ≤ W := by
      have lk : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
      rw [← add_one_mul]
      refine (mul_le_mul_of_nonneg_right lk hh.le).trans_eq ?_
      exact mul_div_cancel₀ W hm'.ne'
    have p := room (k * h) h (mul_nonneg (Nat.cast_nonneg _) hh.le) hh fits
    have tb : O.Tick D x b := p.tick

    have tb' : O.Tick D x (addC b h) := p.tick'
    have low : b ≤ b + h • F := fun s =>
      le_add_of_nonneg_right (mul_nonneg hh.le (t.nonneg s))
    have high : b + h • F ≤ addC b h := fun s =>
      add_le_add le_rfl (mul_le_of_le_one_right hh.le (t.le_one s))
    have tick : O.Tick D x (b + h • F) :=
      ⟨tb.wide, tb.valid.up (O.costs.add_mem tb.mem (O.costs.smul_mem _ t.mem)) low,
        tb'.below.mono high⟩
    refine ⟨tick, ?_⟩
    unfold Pillar.loss
    simp_rw [drop_eq_gap]
    exact leak tb tick low ((lt h hh hs).mono fun _ e => e _)

end

namespace Register

variable {g : I → Gear} {X : Wire g}

section
variable {S : Type*} {p : Register U g S X} {n : ℕ}
    {a : Fin n → S → ℝ} {b : S → ℝ}

lemma Pays.cover {E : Plate g X} (h : ∀ j, p.Pays (a j) E)
    (cover : ∀ s, ∃ j, b s ≤ a j s) :
    p.Pays b E := by
  intro k ε he
  filter_upwards [eventually_all.mpr fun j => h j k ε he] with i hi x hx
  obtain ⟨j, le⟩ := cover ((p.crate.stall i).tag x)
  refine (gap_anti_right ?_ _).trans (hi j x hx)
  exact sup_le_sup_left (Depths.D_anti
    (mul_le_mul_of_nonneg_left le (p.crate.stall i).width_pos.le) _) _

lemma Fiscal.cover {E : Fin n → Plate g X} {F : Plate g X}
    {r} (h : p.Fiscal r) (ha : ∀ j, p.Full (a j) (E j)) (hb : p.Full b F)
    (cov : ∀ s, ∃ j, b s ≤ a j s) :
    p.money.pays (fun i => gap (Finset.univ.inf fun j => E j i) (F i)) 0 := by
  apply h.spans hb
  refine Pays.cover (fun j => (ha j).pay.mono (.of_forall fun i => ?_)) cov
  exact Finset.inf_le (Finset.mem_univ j)
end
end Register


namespace Par
variable {c d : Cash U} {v : I → ℝ} {r : ℝ}

lemma refl (c : Cash U) : Par c c :=
  EventuallyEq.refl _ _
lemma symm (e : Par c d) : Par d c :=
  EventuallyEq.symm e
lemma trans {c'} (e : Par c d) (e' : Par d c') : Par c c' :=
  EventuallyEq.trans e e'

lemma pays (e : Par c d) (h : d.pays v r) : c.pays v r :=
  Tendsto.congr' (e.mono fun _ hi => by dsimp; rw [hi]) h

lemma min (e : Par c d) (h : d.min r v) : c.min r v := by
  intro ε he
  filter_upwards [h ε he, e] with i hi ei
  rwa [ei]

lemma max (e : Par c d) (h : d.max r v) : c.max r v := by
  intro ε he
  filter_upwards [h ε he, e] with i hi ei
  rwa [ei]

end Par

namespace Register
variable {g : I → Gear} {X : Wire g} {L : Shelves g} {x : σ → ℝ}
    {p : Register U g O.S X} {D : ℝ}

lemma room_tick (debit : ¬ O.credit) (deep : p.crate.Deep D)
    {a} (t : O.Tick D x a) :
    p.crate.Room a := by
  obtain ⟨_, h, u⟩ := t.below
  exact ⟨t.valid.nonneg debit, D, deep, fun s =>
    (u s).trans (WithTop.coe_lt_coe.mp h).le⟩


lemma Promising.tag (h : p.Promising O L x) {a} (room : p.crate.Room a) :
    p.Full a (p.sticker L a) :=
  Printable.full h.printable room

lemma Promising.shelved (h : p.Promising O L x) (w : Weather U O L)
    {c} (par : Par c p.money) (deep : p.crate.Deep D) :
    Pillar.Shelved (studios g) (yard O D) c x (p.sticker L) := by
  have room {a} (t : O.Tick D x a) := room_tick w.debit deep t
  have full {a} (t : O.Tick D x a) := h.tag (room t)
  apply shelving
  · intro n _ a b ta tb cov
    exact par.pays (h.fiscal.cover (fun j => full (ta j)) (full tb) cov)
  · intro a k ta tb weak pos
    have t := h.fiscal.gap_limit (full ta) (full tb)
      (room ta) (room tb) (Orchard.le_addC a pos.le)
    rw [h.pay (room ta) weak, h.pay (room tb) (w.sound.weak_shift weak k),
      w.sound.pay_shift ta.mem, add_sub_cancel_left] at t
    exact par.pays t
  · intro a b r ta tb le leak ε he
    have t := par.pays (h.fiscal.gap_limit (full ta) (full tb) (room ta) (room tb) le)
    have bound := h.leak (room ta) (room tb) ta.valid tb.valid le leak.self_of_nhds
    exact (Tendsto.eventually_lt_const (bound.trans_lt (lt_add_of_pos_right r he)) t).mono
      fun _ => le_of_lt

end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
