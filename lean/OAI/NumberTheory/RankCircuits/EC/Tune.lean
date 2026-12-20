module
public import OAI.NumberTheory.RankCircuits.EC.Job
public import OAI.NumberTheory.RankCircuits.EC.Ratio
public import OAI.NumberTheory.RankCircuits.EC.Fix

/-!
# Tuned MW seeds and fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open AddSubgroup Aut

namespace Model
variable (E : Model) {g : Aut.G} {ι : Type*}

lemma ratio_fixed {b : ι → E.Match g}
    (h : ∀ i, E.ratio (b i) = 1)
    (h' : ∀ i j, i ≠ j → E.ratio (b i + b j) = 1)
    {z} (hz : z ∈ AddSubgroup.closure (Set.range b)) :
    E.ratio z = 1 := by
  have hp : ∀ x ∈ AddSubgroup.closure (Set.range b),
      ∀ y ∈ AddSubgroup.closure (Set.range b), E.polar g x y = 1 := by
    intro x hx y hy
    induction hx,hy using closure_induction₂
    case mem x y hx hy =>
      rcases hx with ⟨i,rfl⟩
      rcases hy with ⟨j,rfl⟩
      by_cases e : i = j
      · rw [e,polar_self,h,one_pow]
      simpa [ratio_add,h] using h' i j e
    all_goals simp [Bichar.add_left,Bichar.add_right, Bichar.neg_left,Bichar.neg_right, *]
  induction hz using closure_induction with
  | mem _ hx => exact hx.elim fun i e => e ▸ h i
  | zero => simp
  | add _ _ hx hy ih jh => rw [ratio_add,hp _ hx _ hy,ih,jh]; simp
  | neg _ _ ih => rw [ratio_neg,ih]

lemma lead_fixed {b : ι → Z}
    (hp : ∀ i, E.auto g (pr (b i)) = pr (b i))
    (h : ∀ i, g (E.T.lead (b i)) = E.T.lead (b i))
    (h' : ∀ i j, i ≠ j → g (E.T.lead (b i + b j)) = E.T.lead (b i + b j))
    {z} (hz : z ∈ AddSubgroup.closure (Set.range b)) :
    g (E.T.lead z) = E.T.lead z := by
  let f (i) : E.Match g := ⟨(b i, b i),hp i⟩
  obtain ⟨x,hx,h₁,h₂⟩ : ∃ x ∈ AddSubgroup.closure (Set.range f),
      E.first x = z ∧ E.second x = z := by
    induction hz using closure_induction with
    | mem _ hb =>
      obtain ⟨i,rfl⟩ := hb
      exact ⟨f i, subset_closure (Set.mem_range_self _),rfl,rfl⟩
    | zero => exact ⟨0,zero_mem _,by simp⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨x,hx,rfl,h₂⟩ := ih
      obtain ⟨y,hy,rfl,k₂⟩ := jh
      exact ⟨_,add_mem hx hy,by simp [h₂,k₂]⟩
    | neg _ _ ih =>
      obtain ⟨x,hx,rfl,h₂⟩ := ih
      exact ⟨_,neg_mem hx,by simp [h₂]⟩
  rw [← h₁, lead_ratio, E.ratio_fixed _ _ hx, one_mul, h₁,h₂]
  · exact fun i => (div_eq_one_iff_eq (E.T.lead_ne _)).mpr (h i)
  · exact fun i j e => (div_eq_one_iff_eq (by simp)).mpr (h' i j e)

end Model

lemma lead_sq_congr (T : Theta) {z w}
    (hz : pr (bar z) = 0) (h : pr z = pr w) :
    T.lead z ^ 2 = T.lead w ^ 2 := by
  have hp : pr (w-z) = 0 := by simp [h]
  have hb : phase (w-z) z ^ 2 = 1 := by
    simpa using phase_sq_period hp hz
  conv => rhs; rw [← sub_add_cancel w z, T.lead_period hp]
  rw [mult,mul_pow,mul_pow,eps_sq hp,hb,one_mul,one_mul]

namespace Base

/-- Tuning: finite generation of the lifts of seed, bar-projection
integral and lead rational there. -/
structure Tune (E : Base) (ι : Type) where
  gen : ι → Z
  generates : AddSubgroup.closure (Set.range gen) = E.seed.comap pr
  bar_ok : ∀ z, pr z ∈ E.seed → pr (bar z) = 0
  fixed : ∀ (g : G) z, pr z ∈ E.seed → g (E.T.lead z) = E.T.lead z

variable (E : Base)

abbrev condN (n : ℕ) := n^2 * 2

inductive Deck (n : ℕ) : ℂ → Prop where
  | root : Deck n E.root
  | unity (z : ℂ) (hz : z ^ condN n = 1) : Deck n z
  | x (P : Pt) (hp : P ∈ E.level n) : Deck n (E.T.x P)
  | y (P : Pt) (hp : P ∈ E.level n) : Deck n (E.T.y P)
  | lead (z : Z) (hz : pr z ∈ E.level n) : Deck n (E.T.lead z)

def field (n : ℕ) := Subfield.closure {z | E.Deck n z}
def Fix (n : ℕ) := fixes (E.field n)

variable {n : ℕ} {g : G}

lemma in_field {z : ℂ} (hz : E.Deck n z) : z ∈ E.field n :=
  Subfield.subset_closure hz

lemma mem_Fix
    (root : g E.root = E.root)
    (unity : ∀ z : ℂ, z ^ condN n = 1 → g z = z)
    (point : ∀ P ∈ E.level n, E.auto g P = P)
    (lead : ∀ z, pr z ∈ E.level n → g (E.T.lead z) = E.T.lead z) :
    g ∈ E.Fix n := by
  apply fixes_closure
  intro x hx
  cases hx with
  | root => exact root
  | unity _ h => exact unity _ h
  | x P h => rw [← E.auto_x, point _ h]
  | y P h => rw [← E.auto_y, point _ h]
  | lead z h => exact lead _ h

lemma of_Fix {z : ℂ} (hg : g ∈ E.Fix n) (hz : E.Deck n z) : g z = z :=
  hg _ (E.in_field hz)

lemma fix_point (hg : g ∈ E.Fix n) {P} (hp : P ∈ E.level n) :
    E.auto g P = P :=
  (E.auto_congr (h:=1) (E.of_Fix hg (.x _ hp)) (E.of_Fix hg (.y _ hp))).trans
    (E.auto_one _)

lemma root_pm (g : G) : g E.root = E.root ∨ g E.root = -E.root := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, E.root_sq, map_intCast]

namespace Tune

variable {E} {ι : Type} (T : Tune E ι)
include T

lemma phase_field {z w} (hz : pr z ∈ E.level n) (hw : pr w ∈ E.level n) :
    phase z w ∈ E.field n := by
  apply E.in_field
  apply Deck.unity
  rw [condN,sq]
  apply phase_pow_one <;> rw [← map_nsmul] <;>
    apply T.bar_ok <;> rw [map_nsmul] <;> assumption

lemma ratio_pow (x : E.Match g) (hx : E.point x ∈ E.level n) :
    E.ratio x ^ condN n = 1 := by
  have hx' : pr (E.first (n • x)) ∈ E.seed := by
    rw [Model.pr_first,map_nsmul]
    exact hx
  rw [condN,pow_mul,← Model.ratio_nsmul,Model.ratio,T.fixed _ _ hx',div_pow]
  rw [lead_sq_congr _ (T.bar_ok _ hx')
    (show _ = pr (E.second (n • x)) by rw [← Model.match_eq, E.seed_fixed _ _ hx'])]
  simp

lemma diagonal_pow {z} (hz : pr z ∈ E.level n) (hg : E.auto g (pr z) = pr z) :
    (g (E.T.lead z) / E.T.lead z) ^ condN n = 1 :=
  T.ratio_pow (g:=g) ⟨(z,z),hg⟩ hz

lemma match_in_field (x : E.Match g) (hx : E.point x ∈ E.level n) :
    g (E.T.lead (E.first x)) ∈ E.field n := by
  rw [Model.lead_ratio]
  exact mul_mem (E.in_field (.unity _ (T.ratio_pow _ hx))) (E.in_field
    (.lead _ (by rw [Model.pr_second,E.auto_level]; exact hx)))

lemma stable (n : ℕ) : Stable (E.field n) := by
  apply stable_closure
  intro g x hx
  cases hx with
  | root =>
    rcases E.root_pm g with e|e <;> rw [e]
    · exact E.in_field .root
    · exact (E.field n).neg_mem (E.in_field .root)
  | unity _ h => exact E.in_field (.unity _ (by rw [← map_pow, h, map_one]))
  | x P h => rw [← E.auto_x]; exact E.in_field (.x _ ((E.auto_level _).mpr h))
  | y P h => rw [← E.auto_y]; exact E.in_field (.y _ ((E.auto_level _).mpr h))
  | lead z h => exact T.match_in_field (E.transport g z) h

def gens (n : ℕ) : ι → Z := Z.frac n ∘ T.gen

variable [NeZero n]

lemma mem_closure {z} :
    z ∈ AddSubgroup.closure (Set.range (T.gens n)) ↔ pr z ∈ E.level n := by
  rw [gens, Set.range_comp, ← AddMonoidHom.map_closure,T.generates, E.mem_level,
    ← map_nsmul]
  constructor
  · rintro ⟨w,h,rfl⟩
    rw [Z.nsmul_frac]
    exact h
  · exact fun h => ⟨_,h,Z.frac_nsmul _ _⟩

lemma gens_mem (i) : pr (T.gens n i) ∈ E.level n :=
  T.mem_closure.mp (subset_closure (Set.mem_range_self _))

lemma fixes_level (h : ∀ i, E.auto g (pr (T.gens n i)) = pr (T.gens n i))
    (P) (hp : P ∈ E.level n) : E.auto g P = P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  rw [← T.mem_closure] at hp
  induction hp using closure_induction with
  | mem _ hx => exact hx.elim fun i e => e ▸ h i
  | zero => simp
  | add _ _ _ _ ih jh => simp [ih,jh]
  | neg _ _ ih => simp [ih]

end Tune
end Base
end OAI.NumberTheory.RankCircuits.EC
