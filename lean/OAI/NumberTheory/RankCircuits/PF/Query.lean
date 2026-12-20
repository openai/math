module

public import OAI.NumberTheory.RankCircuits.PF.Protocol
public import OAI.NumberTheory.RankCircuits.QPrice.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

structure Market (V S : Type) extends Tune V where
  ultra : Ultrafilter ℕ
  ρ : ℕ → ℝ
  ρpos : ∀ n, 0 < ρ n
  ρsmall : Filter.Tendsto ρ ultra (nhds 0)
  inc : V → S
  split : ∃ r, r ∘ inc = id

variable {V S A X Y Z K : Type} [Field K]

def Admits (v : AbsoluteValue K ℝ) (χ : K →+ UnitAddCircle) (β : ℝ) : Prop :=
  ∀ z, ‖χ z‖ ≤ exp β * v z

structure Session (P : Market V S) (K : Type) [Field K] where
  v : AbsoluteValue K ℝ
  na : Bool
  k : ℝ
  knn : 0 ≤ k
  kle : k ≤ P.μ
  nat : na = true → ∀ n : ℕ, v n ≤ 1
  arch : na = false → ∀ n : ℕ, v n = n
  test : ∃ χ : K →+ UnitAddCircle, Admits v χ 0 ∧ 1/8 < ‖χ 1‖

@[scoped cash_rule rhs]
lemma log2pos : 0 < log 2 := Real.log_pos (by cash)

def bits (X : Type) : ℕ := Nat.clog 2 (Nat.card X)

def fmt (X : Type) : ℝ := log (Nat.card X)

lemma card_le_bits (X : Type) [Fintype X] : Fintype.card X ≤ 2 ^ bits X := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.le_pow_clog (by decide) _


@[scoped cash_rule rhs]
lemma fmt_nonneg (X : Type) : 0 ≤ fmt X := by
  unfold fmt
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.log_nonneg (by cash)

lemma bits_le (X : Type) : (bits X : ℝ) * log 2 ≤ 2 * fmt X := by
  rcases le_or_gt (Nat.card X) 1 with hx | hx
  · have : bits X ≤ 0 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa)
    cash
  have hlo : log 2 ≤ fmt X := Real.log_le_log (by cash) (by cash)
  let b := ⌈fmt X / log 2⌉₊
  have he : fmt X ≤ b * log 2 := by cash
  have h := Real.exp_le_exp.mpr he
  rw [fmt, Real.exp_log (by cash), Real.exp_nat_mul, Real.exp_log (by cash)] at h
  have : bits X ≤ b := (Nat.clog_le_iff_le_pow (by decide)).mpr (by exact_mod_cast h)
  cash

lemma nonempty_tensor {T : X → K} (h : T ≠ 0) : Nonempty X := by
  by_contra! hempty; exact h (Subsingleton.elim ..)

variable {P : Market V S}

namespace Session

variable (s : Session P K)

def ht (T : X → K) : ℝ := log (⨆ x, s.v (T x))

lemma ht_spec [Finite X] {T : X → K} (h : T ≠ 0) :
    (∀ x, s.v (T x) ≤ exp (s.ht T)) ∧
      ∃ x, T x ≠ 0 ∧ s.v (T x) = exp (s.ht T) := by
  have := nonempty_tensor h
  obtain ⟨x,hx⟩ := Finite.exists_max (fun x => s.v (T x))

  obtain ⟨y,hy⟩ : ∃ y, T y ≠ 0 := Function.ne_iff.mp h
  have hp : 0 < s.v (T x) := (s.v.pos hy).trans_le (hx y)
  have he : (⨆ y, s.v (T y)) = s.v (T x) :=
    le_antisymm (ciSup_le hx) (le_ciSup (Set.finite_range (fun x => s.v (T x))).bddAbove x)
  rw [ht, he, Real.exp_log hp]
  exact ⟨hx, x, fun h => by simp [h] at hp, rfl⟩

end Session

def reply [Fintype X] (g : A × X → ℕ) (χ : K →+ UnitAddCircle)
    (T : X → K) (a : A) : UnitAddCircle :=
  ∑ x, g (a,x) • χ (T x)

lemma Box.descend (P : Market V S) {M : Layout V A} {g}
    (h : Box (M.map P.inc) g) : Box M g := by
  obtain ⟨r,hr⟩ := P.split
  refine ⟨?_,h.2⟩
  simpa [← Layout.map_comp, hr, Layout.map_id] using h.1.map r

namespace Session

variable [Fintype X]

def Good (s : Session P K) (L : Layout S X) (T : X → K) (b : ℝ) : Prop :=
  ∀ ⦃A : Type⦄ (M : Layout V A) {g}, Box ((M.map P.inc).prod L) g →
    ∀ {χ β}, Admits s.v χ β → ∀ τ,
      P.Serves M (reply g χ T) τ (b + P.μ * τ * log 2 + s.k * β)

def q (s : Session P K) (L : Layout S X) (T : X → K) : ℝ :=
  sInf {b | s.Good L T b}


end Session

lemma Admits.mul {v : AbsoluteValue K ℝ} {χ β} (h : Admits v χ β)
    {z : K} {r : ℝ} (hz : v z ≤ exp r) :
    Admits v (χ.comp (AddMonoidHom.mulLeft z)) (β + r) := by
  intro w
  refine (h (z*w)).trans ?_
  rw [map_mul, Real.exp_add]
  cash [Real.exp_pos β, v.nonneg w]

lemma box_eq [Finite Y] [DecidableEq Y] {L : Layout S X} {M : Layout S Y} {f g}
    (hf : L.Local M f) (hg : L.Local M g) :
    Box L (fun x => if f x = g x then 1 else 0) :=
  ⟨Layout.pure_eq hf hg, fun _ => by dsimp; split <;> decide⟩

namespace Session

variable [Fintype X] {s : Session P K} {L : Layout S X} {T : X → K} {b : ℝ}

lemma Good.lower (h : s.Good L T b) (ht : T ≠ 0) :
    s.k * s.ht T - P.μ * 3 * log 2 ≤ b := by
  classical
  obtain ⟨χ,hχ,h1⟩ := s.test
  obtain ⟨x,hx,e⟩ := (s.ht_spec ht).2
  have hz : s.v (T x)⁻¹ ≤ exp (-s.ht T) := by rw [map_inv₀, e, Real.exp_neg]
  let g (a : P.Y × X) := if x = a.2 then (1:ℕ) else 0
  have hb : Box ((P.L.map P.inc).prod L) g :=
    box_eq (M := L) (fun _ _ _ _ => Layout.refl ..) (fun _ _ _ h => h.2)

  rcases h P.L hb (hχ.mul hz) 3 with tiny | ⟨n,c,_⟩
  · have := tiny P.hits.choose
    simp [reply,g,ite_smul,hx] at this
    cash unfold [err]
  cash [P.mpos]

lemma Good.bound (h : s.Good L T b) (ht : T ≠ 0) : s.q L T ≤ b :=
  csInf_le ⟨_, fun _ hb => Good.lower hb ht⟩ h

lemma fee {A : Type} {M : Layout V A} {g χ β} {τ : ℕ} (ht : T ≠ 0)
    (hg : Box ((M.map P.inc).prod L) g) (hχ : Admits s.v χ β)
    (h : ¬ Tiny (reply g χ T) τ) :
    0 ≤ s.ht T + β + τ * log 2 + fmt X := by
  by_contra! hh
  apply h
  intro a
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (exp (β + s.ht T)) ?_).trans ?_)
  · intro x _
    have hp : ‖χ (T x)‖ ≤ exp (β + s.ht T) := by
      rw [Real.exp_add]
      exact (hχ _).trans (mul_le_mul_of_nonneg_left ((s.ht_spec ht).1 x) (Real.exp_pos _).le)
    have := hg.2 (a,x)
    interval_cases g (a,x)
    · simpa using (Real.exp_pos (β + s.ht T)).le
    · simpa
  · have := nonempty_tensor ht
    have H := Real.exp_le_exp.mpr (show fmt X + (β + s.ht T) ≤ -(τ * log 2) from by cash)
    rw [Finset.card_univ, nsmul_eq_mul]
    rwa [Real.exp_add, fmt, Nat.card_eq_fintype_card, Real.exp_log (by positivity), Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by cash)] at H


variable [Fintype V] [Nonempty V]

lemma direct {M : Layout V A} {g} (hg : Box ((M.map P.inc).prod L) g)
    (χ : K →+ UnitAddCircle) (T : X → K) (τ) :
    P.Serves M (reply g χ T) τ (P.m * P.c * bits X) := by
  unfold reply
  rw [← zero_add (_ * _ * _)]
  refine Tune.serves_sum (card_le_bits _) (fun x => ?_)
  have hf : (M.map P.inc).Local ((M.map P.inc).prod L) (fun a => (a,x)) :=
    fun _ _ _ h => ⟨h,Layout.refl ..⟩
  exact P.serves_box ((hg.pull hf).descend P) _ _

variable (s L)

lemma direct_good (ht : T ≠ 0) :
    s.Good L T (P.m * P.c * bits X + s.k * (s.ht T + fmt X)) := by
  intro A M g hg χ β hχ τ
  by_cases h : Tiny (reply g χ T) τ
  · exact .inl h
  refine (direct hg χ T τ).mono ?_
  cash [fee ht hg hχ h, s.knn, s.kle, τ * log 2]

lemma good (ht : T ≠ 0) : s.Good L T (s.q L T) := by
  intro A M g hg χ β hχ τ
  refine Tune.serves_limit (fun b hb => ?_)
  have h : s.q L T < b - s.k * β - P.μ * τ * log 2 := by cash
  have hne : {a | s.Good L T a}.Nonempty := ⟨_, s.direct_good L ht⟩
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt hne h
  change s.Good L T a at ha
  exact (ha M hg hχ τ).mono (by cash)

end Session
end OAI.NumberTheory.RankCircuits.PF
