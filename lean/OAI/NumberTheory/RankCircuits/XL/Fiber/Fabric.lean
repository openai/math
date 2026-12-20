module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Reach
public import OAI.NumberTheory.RankCircuits.XL.Silk.Mic

/-!
# An interface for algebraization on a two-chart model

The surface will have points x with incident vertical components v.
Some fibers over a point can be singular. For algebraization we will
use only

* intersection-of-valuation-like properties (including compatibility
  of local membership with testing divisibility by z on incident v);
* sections in every degree with exact jet lifting for large twist
  difference;
* completeness for the spaces of sections.

Here we package these inputs for later arguments (to be proved for our
models). We also prove algebraization for formal sections and, as a
quick application, a simple connectivity property.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk

variable {F : Type*} [Field F]

/-- Complete module, formulated with consecutive differences. -/
def Thick (z : F) (L : Span F) : Prop :=
  ∀ s : ℕ → F, s 0 ∈ L →
    (∀ i, s (i+1) - s i ∈ L * ⌜z ^ i⌝) →
    ∃ a ∈ L, ∀ i, a - s i ∈ L * ⌜z ^ i⌝

/-- Closed under roots in the field. -/
def RootClosed (K R : Span F) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃n : ℕ⦄, 0 < n → x ^ n ∈ R → x ∈ R

/-- Algebraization hypotheses. -/
structure Fabric (F : Type*) [Field F] (P V : Type*) where
  K : Span F
  z : F
  W : V → Span F
  R : P → Span F
  m : P → Span F
  t : P → F
  L : ℕ → Span F
  gap : ℕ
  -- field
  safe : Safe K
  nz : z ≠ 0
  -- vertical
  existsV : Nonempty V
  finiteV : Finite V
  wle (v : V) : W v ≤ K
  vertical (v : V) : Local (W v) (W v * ⌜z⌝)
  wroot (v : V) : RootClosed K (W v)
  separated (v : V) {a} : (∀ n : ℕ, a ∈ W v * ⌜z ^ n⌝) → a = 0
  weak (f : V → F) : (∀ v, f v ∈ W v) → ∃ a, ∀ v, a - f v ∈ W v * ⌜z⌝
  -- points
  point (x : P) : Local (R x) (m x)
  rle (x : P) : R x ≤ K
  rz (x : P) : z ∈ m x
  rroot (x : P) : RootClosed K (R x)
  shut (x : P) : Shut (R x) (m x)
  detect {x a} (n : ℕ) : a ∈ R x →
    (∀ v, R x ≤ W v → a ∈ W v * ⌜z ^ n⌝) → a ∈ R x * ⌜z ^ n⌝
  rt (x : P) : t x ∈ R x
  wt (x : P) (v : V) : UnitAt (W v) (t x)
  -- sections
  mem {d a} : a ∈ L d ↔ (∀ v, a ∈ W v) ∧ ∀ x, a * t x ^ d ∈ R x
  clear {a} : (∀ v, a ∈ W v) →
    ∃ d, ∃ D ∈ L d, (∀ v, UnitAt (W v) D) ∧ D * a ∈ L d
  thick (d : ℕ) : Thick z (L d)
  jet {D d e} : e + gap ≤ d → D ∈ L e → D ≠ 0 →
    ∀ b : P → F, (∀ x, b x ∈ R x) →
    ∀ a : V → F, (∀ v, a v ∈ W v) →
    (∀ x v, R x ≤ W v → a v * t x ^ d - b x ∈ W v * ⌜D⌝) →
    ∃ f ∈ L d, (∀ x, f * t x ^ d - b x ∈ R x * ⌜D * t x ^ e⌝) ∧
      ∀ v, f - a v ∈ W v * ⌜D⌝

namespace Fabric

variable {P V : Type*} {a b D : F} {d e : ℕ}

variable (T : Fabric F P V)

lemma tw (x : P) (d : ℕ) (v : V) : UnitAt (T.W v) (T.t x ^ d) := by
  silk [T.vertical v,T.wt x v,inv_pow (T.t x) d]

lemma meter (v : V) :
    Safe T.K ∧ T.z ≠ 0 ∧ Local (T.W v) (T.W v * ⌜T.z⌝) ∧ T.W v ≤ T.K :=
  ⟨T.safe,T.nz,T.vertical v,T.wle v⟩

lemma site (x : P) :
    Safe T.K ∧ T.z ≠ 0 ∧ Local (T.R x) (T.m x) ∧ T.R x ≤ T.K ∧
      T.z ∈ T.m x ∧ T.t x ∈ T.R x ∧ T.t x ≠ 0 :=
  ⟨T.safe,T.nz,T.point x,T.rle x,T.rz x,T.rt x,(T.wt x T.existsV.some).ne⟩

lemma lv (d : ℕ) (v : V) : T.L d ≤ T.W v :=
  fun _ h => (T.mem.mp h).1 v

lemma lk (d : ℕ) : T.L d ≤ T.K :=
  (T.lv d T.existsV.some).trans (T.wle _)

lemma lx (x : P) (d : ℕ) : T.L d * ⌜T.t x ^ d⌝ ≤ T.R x := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := mem_mul_atom.mp hf
  exact (T.mem.mp hg).2 x

lemma one (d : ℕ) : (1 : F) ∈ T.L d :=
  T.mem.mpr ⟨fun v => (T.vertical v).box.one_mem, fun x => by silk [T.site x]⟩

lemma zL (d : ℕ) : T.z ∈ T.L d :=
  T.mem.mpr ⟨fun v => by silk [T.vertical v],fun x => by silk [T.site x]⟩

lemma product (d e : ℕ) : T.L d * T.L e ≤ T.L (d+e) := by
  refine Span.mul_le.mpr (fun a b ha hb => T.mem.mpr ⟨fun v => ?_,fun x => ?_⟩)
  · silk [T.vertical v,T.lv d v,T.lv e v]
  rw [pow_add, mul_mul_mul_comm]
  silk [T.point x,T.lx x d,T.lx x e]

lemma over (d : ℕ) : Over (T.L 0) (T.L d) :=
  by simpa only [Over,zero_add] using T.product 0 d

lemma powers (d n : ℕ) : T.L d ^ n ≤ T.L (d*n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Span.one_le.mpr (T.one _)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    silk [T.product (d*n) d]

lemma mono (h : d ≤ e) : T.L d ≤ T.L e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  silk [T.one k,T.product d k]

lemma split (ha : a ∈ T.L d) (i : ℕ)
    (h : ∀ v, a ∈ T.W v * ⌜T.z ^ i⌝) : a ∈ T.L d * ⌜T.z ^ i⌝ := by
  have : a / T.z ^ i ∈ T.L d := by
    refine T.mem.mpr ⟨fun v => by silk [h v],fun x => ?_⟩
    have := T.detect i ((T.mem.mp ha).2 x) (fun v _ => by
      silk [h v,T.tw x d v,T.vertical v])
    silk
  silk [T.nz]

/-- Horizontal-divisor jets. -/
lemma stencil (hd : e + T.gap ≤ d) (hD : D ∈ T.L e)
    (u : ∀ v, UnitAt (T.W v) D) (b : P → F) (hb : ∀ x, b x ∈ T.R x) :
    ∃ f ∈ T.L d, ∀ x, f * T.t x ^ d - b x ∈ T.R x * ⌜D * T.t x ^ e⌝ := by
  obtain ⟨f,hf,h,_⟩ := T.jet hd hD (u T.existsV.some).ne b hb
    (fun _ => 0) (fun _ => zero_mem _) (fun x v inc => by silk [hb x,u v,T.vertical v])
  exact ⟨f,hf,h⟩

/-- Vertical jets to the limit. -/
lemma algebraize (hd : T.gap ≤ d)
    (a : ℕ → V → F)
    (ha : ∀ i v, a i v ∈ T.W v)
    (step : ∀ i v, a (i+1) v - a i v ∈ T.W v * ⌜T.z ^ i⌝)
    (adapt : ∀ i x, ∃ b ∈ T.R x, ∀ v, T.R x ≤ T.W v →
      a i v * T.t x ^ d - b ∈ T.W v * ⌜T.z ^ i⌝) :
    ∃ f ∈ T.L d, ∀ i v, f - a i v ∈ T.W v * ⌜T.z ^ i⌝ := by
  have stage (i : ℕ) : ∃ f ∈ T.L d, ∀ v, f - a i v ∈ T.W v * ⌜T.z ^ i⌝ := by
    choose b hb h using adapt i
    have z : T.z ^ i ∈ T.L 0 := by silk [T.zL 0,T.one 0,T.over 0]
    obtain ⟨f,hf,_,h⟩ := T.jet (by omega) z (pow_ne_zero _ T.nz) b hb (a i) (ha i) h
    exact ⟨f,hf,h⟩
  choose s hs h using stage
  obtain ⟨f,hf,k⟩ := T.thick d s (hs 0) (fun i =>
    T.split (sub_mem (hs _) (hs _)) i (fun v => by
      silk [step i v,h i v,h (i+1) v,T.vertical v]))
  exact ⟨f,hf,fun i v => by silk [k i,h i v,T.lv d v]⟩

/-- If there are no component crossings there is just one component. -/
lemma connected
    (uniq : ∀ x v w, T.R x ≤ T.W v → T.R x ≤ T.W w → v = w) (v w : V) :
    v = w := by
  classical
  let a (u : V) : F := if u = v then 1 else 0
  obtain ⟨f,_,h⟩ := T.algebraize (d := T.gap) le_rfl (fun _ => a)
    (fun _ u => by dsimp [a]; split <;> silk [T.vertical u])
    (fun _ _ => by silk)
    (fun i x => by
      by_cases hv : T.R x ≤ T.W v
      · refine ⟨_, (T.mem.mp (T.one T.gap)).2 x, fun u hu => ?_⟩
        simp [a,uniq x u v hu hv]
      · exact ⟨0,zero_mem _,fun u hu => by simp [a,show u ≠ v from fun e => hv (e ▸ hu)]⟩)
  have eq (u) : f = a u := sub_eq_zero.mp (T.separated u fun i => h i u)
  symm
  simpa [a] using (eq v).symm.trans (eq w)

end Fabric
end OAI.NumberTheory.RankCircuits.XL.Fiber
