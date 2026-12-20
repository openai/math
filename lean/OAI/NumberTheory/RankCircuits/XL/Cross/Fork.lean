module

public import OAI.NumberTheory.RankCircuits.XL.Auto.CofreeAPI
public import OAI.NumberTheory.RankCircuits.XL.Auto.SymbolProj

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

/-- The finer level V and coarser U: at q, flag and full compact. -/
structure Fork (p q : Primes) (U V : Level) : Prop where
  ne : q ≠ p
  hu : TameLevel p U
  hv : TameLevel p V
  top : U q = ⊤
  bottom : V q = flag q 1
  away {l} : l ≠ q → V l = U l

variable {p q : Primes} {t : Primes → ℤ_[p]} {U V : Level}

theorem Fork.le (r : Fork p q U V) : V ≤ U := by
  intro l
  rcases eq_or_ne l q with rfl|n
  · rw [r.top]; exact le_top
  exact (r.away n).le

theorem fork_at_top (ne : q ≠ p) (hu : TameLevel p U) (u : U q = ⊤) :
    Fork p q U (U.set q (flag q 1)) := by
  refine ⟨ne, hu, ⟨hu.good.set (isOpen_flag q 1), hu.central.set ?_,
    le_trans (Level.set_le (by rw [u]; exact le_top)) hu.neat⟩,
    u, Level.set_self .., fun n => Level.set_ne _ _ _ n⟩
  intro x hx
  obtain ⟨z,rfl⟩ := (GL2.mem_center _).mp hx
  exact scalar_mem_flag ..

theorem fork_at_bottom (ne : q ≠ p) (hv : TameLevel p V) (v : V q = flag q 1) :
    Fork p q (V.set q ⊤) V := by
  have le : V ≤ V.set q ⊤ := Level.le_set le_top
  refine ⟨ne, ⟨hv.good.mono le, hv.central.mono le, ?_⟩,
    hv, Level.set_self .., v, fun n => (Level.set_ne _ _ _ n).symm⟩
  intro l
  rcases eq_or_ne l q with rfl|n
  · rw [Level.neat_ne ne]
    exact le_top
  rw [Level.set_ne _ _ _ n]
  exact hv.neat l

theorem Fork.reps (r : Fork p q U V) :
    Reps U.ga V.ga (fun i => hereK q (Hecke.neighbor q i)) := by
  simp only [← ig_single]
  apply Reps.ig_map
  have s := Hecke.neighbor_reps q
  constructor
  · intro i
    change _ ∈ U.ka
    simp [r.top]
  · intro x hx
    obtain ⟨i,hi⟩ := s.cover (x q) trivial
    use i
    rw [Level.mem_ka]
    intro l
    rcases eq_or_ne l q with rfl|n
    · simpa [r.bottom]
    · simpa [n, r.away n] using (U.mem_ka x).mp hx l
  · intro i j e
    rw [← map_inv, ← map_mul, Level.single_mem_ka, r.bottom] at e
    exact s.unique i j e

theorem W_normalizes {n : ℕ} (h : V q = flag q n) :
    Wq q n ∈ Subgroup.normalizer (V.ga : Set GA) := by
  have m : ∀ x ∈ V.ga, (Wq q n)⁻¹ * x * Wq q n ∈ V.ga := by
    intro x hx
    rw [Level.mem_ga_iff] at hx ⊢
    intro l
    rcases eq_or_ne l q with rfl|ne
    · simp only [map_mul, map_inv, Wq, evG_hereG, h]
      have hl := hx l
      rw [h] at hl
      obtain ⟨k,hk,e⟩ := hl
      obtain ⟨k',hk',e'⟩ := Hecke.conjugate_w_exists _ _ _ hk
      exact ⟨k',hk',by rw [mul_assoc, ← e, e', inv_mul_cancel_left]⟩
    · simpa [Wq, ne] using hx l
  rw [Subgroup.mem_normalizer_iff'']
  refine fun x => ⟨m x, fun e => ?_⟩
  have w := m _ e
  let g := Wq q n
  rw [show (Wq q n)⁻¹ * _ * Wq q n = (g * g)⁻¹ * (x * (g * g)) by dsimp [g]; group,
    Subgroup.mem_center_iff.mp (Wq_sq_center ..) x, inv_mul_cancel_left] at w
  exact w

/-! ## Operators on H -/

def slide (g : GA) : Module.End ℤ_[p] (SymH p t) :=
  DistribSMul.toLinearMap _ _ g

def trL (q : Primes) : Module.End ℤ_[p] (SymH p t) := LowerL q 1 ℤ_[p]
def trR (q : Primes) : Module.End ℤ_[p] (SymH p t) :=
  (trL q).comp (slide (Wq q 1))

def both (q : Primes) : SymH p t →ₗ[ℤ_[p]] SymH p t × SymH p t :=
  (trL q).prod (trR q)

def trSum {ι : Type} [Fintype ι] (g : ι → GA) : Module.End ℤ_[p] (SymH p t) :=
  ∑ i, slide (g i)

theorem trSum_apply {ι : Type} [Fintype ι] (g : ι → GA) (x : SymH p t) :
    trSum g x = ∑ i, g i • x := LinearMap.sum_apply ..

theorem trL_apply (x : SymH p t) : trL q x = Lower q 1 x := rfl

theorem trR_apply (x : SymH p t) : trR q x = trL q (Wq q 1 • x) := rfl

theorem both_apply (x : SymH p t) : both q x = (trL q x, trR q x) := rfl

theorem trR_sph {x : SymH p t} (h : Sph q x) : trR q x = Hec q x :=
  h.lower_one_W

namespace Fork

variable {x : SymH p t}

theorem fixed_trL (r : Fork p q U V) (hx : Fixed V x) : Fixed U (trL q x) := by
  rw [trL_apply, Lower_one, fixed_iff]
  exact fun _ ha => r.reps.fixed_trace (fixed_iff.mp hx) ha

theorem fixed_trR (r : Fork p q U V) (hx : Fixed V x) : Fixed U (trR q x) :=
  r.fixed_trL (hx.W r.bottom)

theorem new_iff (r : Fork p q U V) (hx : Fixed V x) : New q 1 x ↔ both q x = 0 := by
  rw [both_apply, Prod.mk_eq_zero]
  exact ⟨fun n => ⟨n.left,n.right⟩, fun e => ⟨(hx q).mono r.bottom.ge,e.1,e.2⟩⟩

end Fork

/-- The layer of localized symbols at fixed level killed by p^m. -/
def layer (U : Level) (m : ℕ) : Submodule ℤ_[p] (SymH p t) :=
  fixedKilled (SymH p t) ℤ_[p] U (p.val ^ m)

theorem mem_layer {m : ℕ} {x : SymH p t} :
    x ∈ layer U m ↔ Fixed U x ∧ (p.val ^ m : ℕ) • x = 0 := Iff.rfl

abbrev Functional (p : Primes) (t : Primes → ℤ_[p]) := SymH p t →ₗ[ℤ_[p]] Divs p

end OAI.NumberTheory.RankCircuits.XL.Cross
