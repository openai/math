module

public import OAI.NumberTheory.RankCircuits.Modular.Mixture
public import OAI.NumberTheory.RankCircuits.Cash
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

structure Pattern (V : Type) where
  Y : Type
  [finiteY : Fintype Y]
  L : Layout V Y
  pat : Y → ℕ
  bit : ∀ y, pat y ≤ 1
  hits : ∃ y, pat y = 1

attribute [instance] Pattern.finiteY

structure Tune (V : Type) extends Pattern V where
  /-- Copies per broadcast bit -/
  c : ℕ
  cpos : 0 < c
  /-- Cost per pattern copy -/
  m : ℝ
  mpos : 0 < m
  /-- Precision penalty -/
  μ : ℝ
  μpos : 0 < μ

namespace Pattern
variable {V : Type} (P : Pattern V)

/-- cost expansion coefficient -/
def C : ℕ := max 1 (Nat.clog 2 (Fintype.card P.Y))

def rat (n) (yy : Fin n → P.Y) : ℚ := tpow (fun y => (P.pat y : ℚ)) n yy

end Pattern

/-- The circle reduction map. -/
def res : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _

/-- Reduction of rationals. -/
def resQ : ℚ →+ UnitAddCircle := res.comp (Rat.castHom ℝ).toAddMonoidHom

def err (τ : ℕ) : ℝ := (2 ^ τ)⁻¹

@[simp] lemma err_pos (τ) : 0 < err τ := by cash unfold [err]


variable {V X : Type}

namespace Pattern

open Modular

def Answers (P : Pattern V) (L : Layout V X) (u : X → UnitAddCircle)
    (τ n k r : ℕ) : Prop :=
  ∃ f : X × (Fin n → P.Y) → ℚ, Mixture k r (L.prod (P.L.pow n)) f ∧
    ∀ x, ‖u x - resQ (∑ y, f (x,y) * P.rat n y)‖ ≤ err τ

variable {P : Pattern V} {L : Layout V X} {u : X → UnitAddCircle} {τ n k r : ℕ}
  [Fintype V]

lemma Answers.succ (h : P.Answers L u τ n k r) : P.Answers L u τ (n+1) k r := by
  classical
  obtain ⟨y,hy⟩ := P.hits
  obtain ⟨f,hf,he⟩ := h
  let L' := L.prod (P.L.pow (n+1))
  have ha : L'.Local (L.prod (P.L.pow n)) (fun a => (a.1, Fin.tail a.2)) :=
    fun _ _ _ e => ⟨e.1, fun _ => e.2 _⟩
  have hb : L'.Local P.L (fun a => a.2 0) := fun _ _ _ e => e.2 _
  have hc : L'.Local P.L (fun _ => y) := fun _ _ _ _ => Layout.refl ..
  refine ⟨_, (hf.pull ha).mul (Pure.eq hb hc).mix, fun x => ?_⟩
  rw [← (Fin.consEquiv (fun _ => P.Y)).sum_comp, Fintype.sum_prod_type_right]
  simpa [rat, tpow_apply, Fin.prod_univ_succ, hy, Fin.consEquiv] using he x


lemma Answers.mono {n' k' r'} (h : P.Answers L u τ n k r)
    (hn : n ≤ n') (hk : k ≤ k') (hr : r ≤ r') : P.Answers L u τ n' k' r' := by
  induction n', hn using Nat.le_induction with
  | base => obtain ⟨f,hf,e⟩ := h; exact ⟨f,hf.mono hk hr,e⟩
  | succ n _ ih => exact ih.succ

end Pattern

variable {I : Type} [Fintype I] {d τ : ℕ}

lemma err_sum {f : I → UnitAddCircle} (h : ∀ i, ‖f i‖ ≤ err (τ+d))
    (hd : Fintype.card I ≤ 2^d) : ‖∑ i, f i‖ ≤ err τ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold err
  rw [pow_add, mul_inv]
  cash

def Tiny (u : X → UnitAddCircle) (τ : ℕ) : Prop := ∀ x, ‖u x‖ ≤ err τ

namespace Tune

def Answer (P : Tune V) (L : Layout V X) (u : X → UnitAddCircle)
    (τ n : ℕ) : Prop :=
  P.Answers L u τ n (τ + P.C*n) (n / P.c)

def Serves (P : Tune V) (L : Layout V X) (u : X → UnitAddCircle)
    (τ : ℕ) (b : ℝ) : Prop :=
  Tiny u τ ∨ ∃ n : ℕ, P.m * n ≤ b ∧ P.Answer L u τ n


variable {P : Tune V} {L : Layout V X} {u : X → UnitAddCircle} {n : ℕ} {b : ℝ}

lemma Serves.mono {b'} (h : P.Serves L u τ b) (le : b ≤ b') : P.Serves L u τ b' := by
  rcases h with h | ⟨n,c,h⟩
  · exact .inl h
  · exact .inr ⟨n,c.trans le,h⟩

lemma serves_limit (h : ∀ b', b < b' → P.Serves L u τ b') : P.Serves L u τ b := by
  classical
  by_cases ht : Tiny u τ
  · exact .inl ht
  obtain ⟨n,_,h'⟩ := (h (b+1) (by cash)).resolve_left ht
  let hex : ∃ n, P.Answer L u τ n := ⟨_,h'⟩
  refine .inr ⟨_, ?_, Nat.find_spec hex⟩
  refine le_of_forall_gt_imp_ge_of_dense (fun b' hb' => ?_)
  obtain ⟨n',hn',ha'⟩ := (h b' hb').resolve_left ht
  cash [Nat.find_min' hex ha', P.mpos]

open Modular

variable [Fintype V] [Nonempty V]

lemma Serves.answer (h : P.Serves L u τ b) (hb : b < P.m * (n + (1:ℝ))) :
    P.Answer L u τ n := by
  rcases h with h | ⟨n',b',h⟩
  · refine ⟨_, ((Pure.const _ Small.zero).mix.mono le_rfl (Nat.zero_le _)), ?_⟩
    simpa [Tiny] using h
  · have hle : n' ≤ n := by cash [P.mpos]
    exact Pattern.Answers.mono h hle (by gcongr) (by gcongr)


lemma serves_sum {u : I → X → UnitAddCircle}
    (hd : Fintype.card I ≤ 2^d) (h : ∀ i, P.Serves L (u i) (τ+d) b) :
    P.Serves L (fun x => ∑ i, u i x) τ (b + P.m * P.c * d) := by
  rcases lt_or_ge b 0 with hb | hb
  · refine .inl (fun x => err_sum (fun i => ?_) hd)
    rcases h i with ht | ⟨n,c,_⟩
    · exact ht x
    · exfalso; cash [P.mpos]
  let n := ⌊b / P.m⌋₊
  refine .inr ⟨n + P.c*d, by cash [P.mpos], ?_⟩
  have H i : P.Answer L (u i) (τ+d) n :=
    (h i).answer (by cash [P.mpos])
  apply Pattern.Answers.mono (n := n) (k := τ+d + P.C*n) (r := d+n/P.c)
  · choose f hf he using H
    refine ⟨fun a => ∑ i, f i a, ?_, ?_⟩
    · choose z hz e using fun i => (hf i).padded
      refine ⟨I × Fin (2^(n/P.c)), inferInstance, _, ?_, fun i => hz i.1 i.2, ?_⟩
      · rw [Fintype.card_prod, Fintype.card_fin, pow_add]; gcongr
      · simp only [e, Fintype.sum_prod_type, implies_true]
    · intro x
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm, map_sum, ← Finset.sum_sub_distrib]
      exact err_sum (fun i => he i x) hd
  · omega
  · cash [P.cpos] unfold [Pattern.C]
  · rw [Nat.add_mul_div_left _ _ P.cpos]
    omega


end Tune

lemma bounded_factors [Fintype V] [Nonempty V]
    {L : Layout V X} {g : X → ℕ} {a : ℕ}
    (h : L.Pure g) (ha : ∀ x, g x ≤ a) :
    ∃ f : V → X → ℕ, (∀ i, L.At i (f i)) ∧ (∀ i x, f i x ≤ a) ∧
      ∀ x, g x = ∏ i, f i x := by
  obtain ⟨f,hf,e⟩ := h.factor_all
  refine ⟨fun i x => min (f i x) a, fun i x y h => by simp only [hf i x y h],
    fun _ _ => min_le_right .., fun x => ?_⟩
  rcases Nat.eq_zero_or_pos (g x) with h|h
  · refine le_antisymm (by omega) ?_
    rw [e]
    exact Finset.prod_le_prod (fun _ _ => min_le_left ..)
  rw [e]
  refine Finset.prod_congr rfl (fun i hi => (min_eq_left ?_).symm)
  exact (Nat.le_of_dvd h (by rw [e]; exact Finset.dvd_prod_of_mem _ hi)).trans (ha x)

/-- Zero-one valued pure. -/
def Box (L : Layout V X) (g : X → ℕ) : Prop :=
  L.Pure g ∧ ∀ x, g x ≤ 1

open Modular

lemma Box.small [Fintype V] [Nonempty V] {L : Layout V X} {g : X → ℕ} (h : Box L g) :
    Pure 0 L (fun x => g x) := by
  obtain ⟨f,hf,h1,e⟩ := bounded_factors h.1 h.2
  refine Pure.iff.mpr ⟨fun i x => f i x, fun i x y h => by simp only [hf i x y h],
    fun i x => ⟨by cash [h1 i x], f i x, by simp⟩, fun x => by rw [e, Nat.cast_prod]⟩


lemma norm_res (r : ℝ) : ‖res r‖ ≤ |r| := by
  exact QuotientAddGroup.norm_mk_le_norm

lemma dyadic (u : UnitAddCircle) (τ : ℕ) :
    ∃ q : ℚ, Small τ q ∧ ‖u - resQ q‖ ≤ err τ := by
  let r : ℝ := AddCircle.equivIco 1 0 u
  have h : res r = u := AddCircle.coe_equivIco
  have hr : 0 ≤ r ∧ r < 0 + 1 := (AddCircle.equivIco 1 0 u).property
  let z := ⌊r * 2^τ⌋
  have h₁ : 1 ≤ 2^τ := Nat.one_le_two_pow
  have hz : 0 ≤ z ∧ z ≤ 2^τ := by
    constructor
    · exact Int.floor_nonneg.mpr (by cash)
    · exact_mod_cast (show (z:ℝ) ≤ 2^τ from by cash)
  refine ⟨z / 2^τ, ⟨?_, z, by cash⟩, ?_⟩
  · have h₂ : (1:ℚ) ≤ 2^τ := by exact_mod_cast h₁
    have h₃ : (z:ℚ) ≤ 2^τ := by exact_mod_cast hz.2
    cash -zeta
  change ‖u - res (Rat.cast _)‖ ≤ _
  rw [← h, ← map_sub]
  refine (norm_res _).trans ?_
  push_cast
  rw [← mul_div_cancel_right₀ r (by cash : (2:ℝ)^τ ≠ 0), ← sub_div]
  cash unfold [err]


lemma Box.pull {Y} {L : Layout V X} {g : X → ℕ} (h : Box L g)
    {M : Layout V Y} {f : Y → X} (hf : M.Local L f) :
    Box M (fun y => g (f y)) :=
  ⟨h.1.pull hf, fun _ => h.2 _⟩

namespace Pattern

def word (P : Pattern V) (n) : (Fin n → P.Y) → ℕ := tpow P.pat n

lemma word_le (P : Pattern V) (n y) : P.word n y ≤ 1 := by
  rw [word, tpow_apply]
  exact Finset.prod_le_one (fun _ _ => P.bit _)

lemma rat_eq (P : Pattern V) (n y) : P.rat n y = ↑(P.word n y) := by
  simp [rat, word]

end Pattern


namespace Tune

variable [Fintype V] [Nonempty V] (P : Tune V)

lemma serves_pattern {L : Layout V X} {n} {g}
    (h : Box (L.prod (P.L.pow n)) g) (z : UnitAddCircle) (τ) :
    P.Serves L (fun x => ∑ y, (g (x,y) * P.word n y) • z) τ (P.m*n) := by
  obtain ⟨q,hq,e⟩ := dyadic z (τ+P.C*n)
  refine .inr ⟨n,le_rfl, _, ((Pure.const _ hq).mul h.small).mix.mono le_rfl
    (Nat.zero_le _), fun x => ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply err_sum (d := P.C*n)
  · intro y
    rw [Pattern.rat_eq, mul_assoc, ← Nat.cast_mul, mul_comm q, ← nsmul_eq_mul,
      map_nsmul, ← smul_sub]
    have h' : g (x,y) * P.word n y ≤ 1 := by cash [h.2 (x,y), P.word_le n y]
    rcases Nat.eq_zero_or_pos (g (x,y) * P.word n y) with hz|hz
    · simpa [hz] using (err_pos _).le
    · simpa [show g (x,y) * P.word n y = 1 by omega] using e
  rw [pow_mul, Fintype.card_fun, Fintype.card_fin]
  apply Nat.pow_le_pow_left
  exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))


lemma serves_box {L : Layout V X} {g} (h : Box L g) (z : UnitAddCircle) (τ) :
    P.Serves L (fun x => g x • z) τ 0 := by
  have hf : (L.prod (P.L.pow 0)).Local L Prod.fst := fun _ _ _ e => e.1
  simpa [Pattern.word] using P.serves_pattern (h.pull hf) z τ

end Tune
end OAI.NumberTheory.RankCircuits.PF
