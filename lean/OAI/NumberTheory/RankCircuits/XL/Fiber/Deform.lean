module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Spools
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Newton

/-!
# Deforming a locally Kummer section

Suppose given a section which is locally Kummer-Cartier modulo z.
That is, locally it is congruent to a unit times an n-th power. Also
assume it does not vanish generically on any vertical component, and that
n is invertible.

We show that after harmlessly **increasing its degree**, it can be
deformed to a genuinely Kummer-Cartier section with the same vertical
reductions. Key is that after increasing the degree the jet stencil now
covers enough of the zero locus (loosely, its (n−1)/n power) for the
linearization to work.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


namespace Fabric

variable {F : Type*} [Field F] {P V : Type*}

variable (T : Fabric F P V)

/-- Permitted Kummer exponents. -/
structure Tame (n : ℕ) : Prop where
  pos : 0 < n
  region (x : P) : UnitAt (T.R x) (n : F)
  vert (v : V) : UnitAt (T.W v) (n : F)
  roots (x : P) {a} : UnitAt (T.R x) a → ∃ c ∈ T.R x, a-c^n ∈ T.m x

variable {f D : F} {n d e : ℕ}

/-- At a point, the local ring modulo a divisor avoiding vertical
components is z-adically complete. -/
lemma local_limit (hD : D ∈ T.L e) (u : ∀ v, UnitAt (T.W v) D)
    {x} {s} (h : Spools T.z (T.R x) s) :
    ∃ a ∈ T.R x, ∀ i, a - s i ∈ T.R x * ⌜D * T.t x ^ e⌝ + T.R x * ⌜T.z ^ i⌝ := by
  classical
  let k := e+T.gap
  let A := T.L k * ⌜T.t x ^ k⌝
  let B := T.R x * ⌜D * T.t x ^ e⌝
  have site := T.site x
  have le : A ≤ T.R x := T.lx x k
  have eq : T.R x = A+B := by
    refine le_antisymm (fun a ha => ?_) (by silk [(T.mem.mp hD).2 x])
    obtain ⟨g,hg,h⟩ := T.stencil le_rfl hD u (fun y => if y = x then a else 0)
      (by intro y; split <;> simp_all only [zero_mem])
    have : g*T.t x ^ k - a ∈ B := by simpa using h x
    silk
  have spool : Spools T.z (A+B) s := eq ▸ h
  obtain ⟨a,ha,H⟩ := ((T.thick k).scale _).modulo (by silk) spool
  exact ⟨a,le ha,fun i => by silk [H i]⟩

lemma of_square (x : P) (nf : f ≠ 0)
    {t a u} (ht : t ∈ T.K) (nt : t ≠ 0)
    (mem : f * t ^ n ∈ T.R x)
    (ha : a ∈ T.R x) (hu : UnitAt (T.R x) u)
    (h : f * t ^ n - u*a^n ∈ T.R x * ⌜(f*t^n) ^ 2⌝) :
    Cartier T.K (T.R x) n f := by
  have site := T.site x
  by_cases m : f*t^n ∈ T.m x
  · have eq : UnitAt (T.R x) (a^n/(f*t^n)) := by
      have : 1-u*(a^n/(f*t^n)) ∈ T.m x := by
        rw [← mul_div_assoc, one_sub_div (by silk : f*t^n ≠ 0)]
        silk
      silk
    refine ⟨t/a,by silk,?_⟩
    rw [div_pow, ← mul_div_assoc]
    silk
  exact ⟨t,ht,by silk⟩

lemma of_formal (x : P) (hf : f ∈ T.L (d*n))
    (vu : ∀ v, UnitAt (T.W v) f)
    {u s} (hu : UnitAt (T.R x) u) (spool : Spools T.z (T.R x) s)
    (h : ∀ i, f * T.t x ^ (d*n) - u*s i ^ n ∈ T.R x * ⌜T.z ^ i⌝) :
    Cartier T.K (T.R x) n f := by
  have sq : f^2 ∈ T.L (d*n*2) := by silk [T.powers (d*n) 2]
  obtain ⟨a,ha,k⟩ := T.local_limit sq
    (fun v => by silk [T.vertical v,vu v]) spool
  rw [pow_mul (m := d*n), ← mul_pow] at k
  have site := T.site x
  have mem := (T.mem.mp hf).2 x
  refine T.of_square x (vu T.existsV.some).ne (t := T.t x ^ d)
    (by silk) (by silk) (by rwa [← pow_mul]) ha hu ?_
  rw [← pow_mul]
  refine T.shut x (by silk) fun i => ?_
  silk! [h i,k i,a^n-s i ^ n,u*a^n-u*s i ^ n]

private structure Layer (n d e : ℕ) (D : F) (u : P → F) (i : ℕ) where
  f : F
  g : P → F
  mem : ∀ x, g x ∈ T.R x
  error : ∀ x, f * T.t x ^ d - u x * g x ^ (n+1) ∈ T.R x * ⌜T.z ^ (i+1)⌝
  room : ∀ x, D * T.t x ^ e ∈ T.R x * (⌜T.z⌝ + ⌜g x ^ n⌝)

private lemma step (tame : T.Tame (n+1)) (gap : e + T.gap ≤ d)
    (hD : D ∈ T.L e) (vu : ∀ v, UnitAt (T.W v) D)
    {u} (hu : ∀ x, UnitAt (T.R x) (u x))
    (i) (a : Layer T n d e D u i) :
    ∃ b : Layer T n d e D u (i+1),
      b.f - a.f ∈ T.L d * ⌜T.z ^ (i+1)⌝ ∧
      ∀ x, b.g x - a.g x ∈ T.R x * ⌜T.z ^ (i+1)⌝ := by
  choose r hr eq using fun x => mem_mul_atom.mp (a.error x)
  obtain ⟨c,hc,k⟩ := T.stencil gap hD vu r hr
  let F' := a.f - c*T.z^(i+1)
  have fix (x) :
      ∃ y, y-a.g x ∈ T.R x * ⌜T.z ^ (i+1)⌝ ∧
       F' * T.t x ^ d - u x * y ^ (n+1) ∈ T.R x * ⌜T.z ^ (i+1+1)⌝ := by
    have site := T.site x
    refine adjust (T.point x).box (tame.region x) (by silk) (by silk) (hu x) (a.mem x) ?_
    unfold F'
    rw [sub_mul, sub_right_comm, ← eq x, mul_right_comm c, ← sub_mul]
    silk [k x,a.room x]
  choose y hy err using fix
  have mem (x) : y x ∈ T.R x := by silk [T.site x,hy x,a.mem x]
  have room (x) : D * T.t x ^ e ∈ T.R x * (⌜T.z⌝ + ⌜y x ^ n⌝) := by
    silk! [T.site x,a.room x,hy x,mem x,y x ^ n - a.g x ^ n]
  refine ⟨⟨F',y,mem,err,room⟩, ?_,hy⟩
  change F' - _ ∈ _
  silk


/-- Kummer classes represented by a choice minimizing vertical order
(simultaneous order zero), with trivial local divisor obstruction
everywhere. -/
structure Bark (n : ℕ) (f : F) : Prop where
  vu : ∀ v, UnitAt (T.W v) f
  cartier : ∀ x, Cartier T.K (T.R x) n f

private lemma lift (tame : T.Tame (n+1)) (gap : e + T.gap ≤ d*(n+1))
    (hD : D ∈ T.L e) (vu : ∀ v, UnitAt (T.W v) D)
    {u} (hu : ∀ x, UnitAt (T.R x) (u x))
    (a : Layer T n (d*(n+1)) e D u 0)
    (hf : a.f ∈ T.L (d*(n+1))) (uf : ∀ v, UnitAt (T.W v) a.f) :
    ∃ f, T.Bark (n+1) f ∧ ∀ v, f - a.f ∈ T.W v * ⌜T.z⌝ := by
  choose next hn hg using T.step tame gap hD vu hu
  let b : ∀ i, Layer T n (d*(n+1)) e D u i := Nat.rec a next
  have over := T.over (d*(n+1))
  obtain ⟨f,hf,lim⟩ := T.thick _ (fun i => (b i).f) hf (fun i => by
    have : (b (i+1)).f - (b i).f ∈ _ := hn _ (b i)
    silk [T.zL 0])
  have close (v) : f - a.f ∈ T.W v * ⌜T.z⌝ := by
    have h := lim 1
    have h1 : (b 1).f - a.f ∈ _ := hn 0 a
    silk [T.lv (d*(n+1)) v]
  have un (v) : UnitAt (T.W v) f := by silk [uf v,close v,T.vertical v]
  refine ⟨f,⟨un,fun x => ?_⟩,close⟩
  have site := T.site x
  have spool : Spools T.z (T.R x) (fun i => (b i).g x) := by
    refine ⟨a.mem x,fun i => ?_⟩
    have : (b (i+1)).g x - (b i).g x ∈ _ := hg i (b i) x
    silk
  refine T.of_formal x hf un (hu x) spool (fun i => ?_)
  rw [← sub_add_sub_cancel _ ((b i).f * _), ← sub_mul]
  silk [lim i,(b i).error x,T.lx x (d*(n+1))]

/-- Deform a locally Kummer section. -/
lemma deform (tame : T.Tame n)
    (hf : f ∈ T.L (d*n)) (uf : ∀ v, UnitAt (T.W v) f)
    (local_form : ∀ x, ∃ u, UnitAt (T.R x) u ∧ ∃ g ∈ T.R x,
      f * T.t x ^ (d*n) - u*g^n ∈ T.R x * ⌜T.z⌝) :
    ∃ F', T.Bark n F' ∧ ∀ v, F' - f ∈ T.W v * ⌜T.z⌝ := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ tame.pos).elim
  | succ n =>
    choose u hu g hg err using local_form
    let e := d*(n+1) + T.gap * n
    have gap : e + T.gap ≤ (d+T.gap)*(n+1) := by
      rw [add_mul,Nat.mul_succ T.gap, ← add_assoc]
    have hD : f ∈ T.L e := T.mono (by dsimp [e]; omega) hf
    let s (x : P) := g x * T.t x ^ T.gap
    refine T.lift tame gap hD uf hu ⟨f,s,fun x => ?_,fun x => ?_,fun x => ?_⟩
      (T.mono (by omega) hD) uf
    · silk [hg x,T.site x]
    · rw [add_mul,pow_add (T.t x), pow_mul (m := T.gap), ← mul_assoc]
      unfold s
      rw [mul_pow, ← mul_assoc (u x), ← sub_mul]
      silk [err x,T.site x]
    · unfold e s
      rw [pow_add,pow_mul (m := T.gap), ← mul_assoc,mul_pow]
      have a := err x
      rw [pow_succ (g x)] at a
      silk [T.site x,hg x,hu x]

end Fabric
end OAI.NumberTheory.RankCircuits.XL.Fiber
