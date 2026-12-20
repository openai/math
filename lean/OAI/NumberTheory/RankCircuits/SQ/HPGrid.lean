module

public import OAI.NumberTheory.RankCircuits.Tally.Arithmetic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.HP

open Growth NSA
open scoped Classical

set_option synthInstance.maxSize 4096

variable (G : Scale)

def size : G.R := G.res (G.v ^ 2)

theorem one_le_size : 1 ≤ size G := by
  have : 1 ≤ G.v ^ 2 := by cash [G.two_le]
  unfold size
  rtrop

/-- Final index. -/
def count : ℕˢ := hnceil ((G.v ^ 2)^2)

theorem count_bounds :
    (G.v ^ 2)^2 ≤ (count G : ℝˢ) ∧ G.Mod (count G : ℝˢ) := by
  have b : (G.v ^ 2)^2 ≤ (count G : ℝˢ) ∧
      (count G : ℝˢ) ≤ (G.v ^ 2)^2 + 1 := by
    constructor <;> cash unfold [count]
  exact ⟨b.1, by trop⟩

@[internal] def D : Obj := HFin (count G + 1)

instance : G.Small (D G) := by
  apply Scale.small_hFin
  rw [hnatCast_add, hnatCast_one]
  trop [count_bounds G]

instance : HFinite (D G) := G.small_hFinite _

@[internal] def first : D G := ★(⟨0, Nat.zero_lt_succ _⟩)

@[internal] def last : D G := ★(Fin.last _)

instance : Nonempty (D G) := ⟨first G⟩

variable {G}

@[internal] def ix (d : D G) : ℕˢ := hval d

/-- Grid coordinate in residue. -/
def pos (d : D G) : G.R := G.res (ix d : ℝˢ)

theorem ix_mod (d : D G) : G.Mod (ix d : ℝˢ) := by
  have : (ix d : ℝˢ) ≤ (count G : ℝˢ) := by
    standardize; exact_mod_cast Nat.le_of_lt_succ d.isLt
  trop [count_bounds G]

@[legal] theorem legal_pos : Legal (@pos G) :=
  Scale.legal_res_of_mod (by legal) ix_mod

theorem pos_nonneg (d : D G) : 0 ≤ pos d := by
  unfold pos; rtrop [ix_mod d]

theorem pos_first : pos (first G) = 0 := by
  have : (ix (first G) : ℝˢ) = 0 := by standardize; simp
  unfold pos; rtrop

theorem pos_last : size G ^ 2 ≤ pos (last G) := by
  unfold size pos
  rw [← Scale.res_pow (by trop)]
  have : ix (last G) = count G := by standardize; rfl
  rw [this]
  rtrop [count_bounds G]

@[internal] def Step (a b : D G) : Prop := ix b = ix a + 1

theorem Step.pos_eq {a b : D G} (h : Step a b) : pos b = pos a + 1 := by
  have : (ix b : ℝˢ) = (ix a : ℝˢ) + 1 := by
    standardize with h
    rw [h]; simp
  unfold pos
  rtrop [ix_mod a, ix_mod b]

theorem first_or_step (b : D G) : b = first G ∨ ∃ a, Step a b := by
  standardize
  cases b with
  | mk i hi =>
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      exact Or.inr ⟨⟨i, Nat.lt_of_succ_lt hi⟩, rfl⟩

theorem last_or_step (a : D G) : a = last G ∨ ∃ b, Step a b := by
  standardize
  cases lt_or_eq_of_le (Nat.le_of_lt_succ a.isLt) with
  | inl h => exact Or.inr ⟨⟨a.val+1, Nat.succ_lt_succ h⟩, rfl⟩
  | inr h => exact Or.inl (Fin.ext h)

theorem exists_near {x : G.R} (hx : 0 ≤ x) (hx' : x ≤ pos (last G)) :
    ∃ d : D G, |pos d - x| ≤ 1 := by
  obtain ⟨d, hd⟩ := Legal.exists_min
    (f := fun d : D G => |pos d - x|) (by legal)
  refine ⟨d, abs_le.mpr ⟨?_,?_⟩⟩
  · rcases last_or_step d with h | ⟨b,h⟩
    · rw [h]; cash
    · cash [hd b, h.pos_eq]
  · rcases first_or_step d with h | ⟨a,h⟩
    · rw [h,pos_first]; cash
    · cash [hd a, h.pos_eq]

/-- Hyperinduction on a legal non-decreasing walk; uses a tilted
minimum. -/
theorem first_le (F : D G → G.R)
    (mono : ∀ a b, Step a b → F a ≤ F b) (d : D G)
    (hF : Legal F := by legal) :
    F (first G) ≤ F d := by
  by_contra h
  let c := (F (first G) - F d) / (1 + pos d)
  have h₁ : 0 < c := by cash [pos_nonneg d]
  have h₂ : F d + c * pos d < F (first G) := by cash [pos_nonneg d]
  obtain ⟨b,hb⟩ := Legal.exists_min (f := fun x => F x + c * pos x) (by legal)
  rcases first_or_step b with e | ⟨a,e⟩
  · subst b; cash -zeta only [hb d, h₂, pos_first (G := G)]
  · cash -zeta only [hb a, h₁, mono a b e, e.pos_eq]

theorem linear (F : D G → G.R) (c : G.R) (h₀ : F (first G) = 0)
    (h : ∀ a b, Step a b → F b = F a + c) (d : D G)
    (hF : Legal F := by legal) :
    F d = pos d * c := by
  have e := first_le (fun x => - |F x - pos x * c|)
    (fun a b s => by cash only [s.pos_eq, h a b s]) d
  rw [h₀,pos_first] at e
  cash

/-! ## Maximum principle -/

private def bP (S r θ F d k : G.R) :=
  k * F + ((d - θ*k)^2 + 6*k + S^2) * r

private def bQ (S r θ F d k : G.R) :=
  k * F + ((d - θ*k - 1)^2 + 3 + 6*k + S^2) * r

section
variable (S r θ F d k : G.R)

private theorem bP_next (hr : 0 < r) (hθ : θ ≤ 1) :
    (1-θ) * bP S r θ F d k + θ * bQ S r θ F d k + F <
      bP S r θ F d (k+1) := by
  have : 0 < (θ^2 + 6 - 4*θ) * r := by cash
  cash (expand := 50) (tier := 0) only [this] unfold [bP, bQ]

private theorem bQ_next (hr : 0 < r) :
    bP S r θ F (d+1) k + bQ S r θ F d k < 2 * bQ S r θ F (d+1) k := by
  cash unfold [bP, bQ]

private theorem bP_init (hS : 1 ≤ S) (hr : 0 < r) {L : G.R}
    (hL : L ≤ S*r) (hd : 0 ≤ d) :
    d*L < bP S r θ F d 0 := by
  cash [(d-S)^2] unfold [bP]

private theorem bQ_init (hr : 0 < r) (hθ : 0 ≤ θ) (hk : 0 ≤ k) :
    bP S r θ F 0 k < bQ S r θ F 0 k := by
  cash [θ*k] unfold [bP, bQ]

end

private theorem max_pair (f g : D G → D G → G.R)
    (hf : Legal f := by legal) (hg : Legal g := by legal) :
    ∃ C, (∀ d k, f d k ≤ C) ∧ (∀ d k, g d k ≤ C) ∧
      ∃ d k, f d k = C ∨ g d k = C := by
  let : Nonempty ((D G ×ᵢ D G) : Obj) := ⟨ipair (first G) (first G)⟩
  obtain ⟨i,hi⟩ := Legal.exists_max
    (f := fun x : D G ×ᵢ D G => max (f (ifst x) (isnd x)) (g (ifst x) (isnd x)))
    (by legal)
  refine ⟨max (f (ifst i) (isnd i)) (g (ifst i) (isnd i)), ?_, ?_, ifst i, isnd i, ?_⟩
  · intro d k; specialize hi (ipair d k)
    rw [ifst_ipair,isnd_ipair] at hi
    exact le_trans (le_max_left ..) hi
  · intro d k; specialize hi (ipair d k)
    rw [ifst_ipair,isnd_ipair] at hi
    exact le_trans (le_max_right ..) hi
  · rcases max_choice (f (ifst i) (isnd i)) (g (ifst i) (isnd i)) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- Recurrences and necessary boundary data. -/
structure Pair (θ F L : G.R) (P Q : D G → D G → G.R) : Prop where
  legalP : Legal P
  legalQ : Legal Q
  theta_nonneg : 0 ≤ θ
  theta_le_one : θ ≤ 1
  init : ∀ d, P d (first G) = pos d * L
  le : ∀ d k, Q d k ≤ P d k
  row : ∀ d k k', Step k k' → P d k' ≤ (1-θ) * P d k + θ * Q d k + F
  col : ∀ d d' k, Step d d' → 2 * Q d' k ≤ P d' k + Q d k

variable {θ F L : G.R} {P Q : D G → D G → G.R}

private theorem barrier (p : Pair θ F L P Q) (S r : G.R)
    (hS : 1 ≤ S) (hr : 0 < r) (hL : L ≤ S*r)
    (x y : D G) :
    P x y ≤ bP S r θ F (pos x) (pos y) := by
  have hp := p.legalP
  have hq := p.legalQ
  have hθ := p.theta_nonneg
  have hθ' := p.theta_le_one
  obtain ⟨C,hP,hQ,d,k,h⟩ := max_pair
    (fun d k => P d k - bP S r θ F (pos d) (pos k))
    (fun d k => Q d k - bQ S r θ F (pos d) (pos k))
    (by unfold bP; legal) (by unfold bQ; legal)
  suffices C < 0 by cash only [this, hP x y]
  rcases h with h|h
  · rcases first_or_step k with e | ⟨i,e⟩
    · rw [e, p.init, pos_first] at h
      cash only [h, bP_init S r θ F _ hS hr hL (pos_nonneg d)]
    · have hstep := bP_next S r θ F (pos d) (pos i) hr hθ'
      rw [← e.pos_eq] at hstep
      cash only [h, hP d i, hQ d i, p.row d i k e, hθ, hθ', hstep]
  · rcases first_or_step d with e | ⟨i,e⟩
    · have hstep := bQ_init S r θ F _ hr hθ (pos_nonneg k)
      have hd : pos d = 0 := by rw [e,pos_first]
      rw [← hd] at hstep
      cash only [h, hP d k, p.le d k, hstep]
    · have hstep := bQ_next S r θ F (pos i) (pos k) hr
      rw [← e.pos_eq] at hstep
      cash only [h, hP d k, hQ i k, p.col i d k e, hstep]

private theorem bP_end (S r θ F d k : G.R) (hS : 1 ≤ S) (hr : 0 < r)
    (hk : S^2 ≤ k) (hd : |d - θ*k| ≤ 1) :
    bP S r θ F d k ≤ k * (F + 8*r) := by
  have : (d - θ*k)^2 + 6*k + S^2 ≤ 8*k := by cash
  cash only [this, hr] unfold [bP]

/-- Our explicit tolerance. -/
def error (L : G.R) : G.R := 9 * ((L+1) / size G)

/-- Any lower affine bound for P also has to respect the
barrier, forcing its characteristic speed score below F
modulo tolerance. -/
theorem Pair.compare (p : Pair θ F L P Q)
    (m c : G.R) (hm : 0 ≤ m) (hm' : m ≤ L)
    (lower : ∀ d k, pos d * m - pos k * c ≤ P d k) :
    θ * m - c ≤ F + error L := by
  let k := last G
  have hk := pos_nonneg k
  obtain ⟨d,hd⟩ := exists_near (x := θ * pos k)
    (by cash [p.theta_nonneg])
    (by cash [p.theta_le_one])
  have hS := one_le_size G
  have hk' : size G ^ 2 ≤ pos k := pos_last
  let r := (L+1) / size G
  have hr : 0 < r := by cash
  have hL : L ≤ size G * r := by cash
  have b := le_trans (lower d k) (le_trans
    (barrier p (size G) r hS hr hL d k) (bP_end _ _ _ _ _ _ hS hr hk' hd))
  have em : (θ * pos k - pos d) * m ≤ pos k * r := by
    cash -zeta only [hm, hm', hS, hk', hr, hL, hd]
  change θ * m - c ≤ F + 9*r
  cash -zeta only [b, em, hk', hS]

end OAI.NumberTheory.RankCircuits.SQ.HP
