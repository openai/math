module

public import OAI.NumberTheory.Langlands.ED.Code.Lagrange

/-!
# Saturation of theta-stable interpolation modules

Unary interpolation modules with theta multiplication
are saturated. Moreover saturation into lower positive degrees
preserves interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill

open ED ED.Torsion ED.Code Filter

/-- A grid of anchors with distinct point classes. -/
structure Net (d : ℤ) where
  ι : Type
  [fin : Fintype ι]
  t : ι → P
  inj : Function.Injective (red ∘ t)
  card : (Fintype.card ι : ℤ) = d

attribute [instance] Net.fin

variable {d : ℤ}

def Net.Fresh (n : Net d) (a : P) := ∀ i, red a ≠ red (n.t i)

lemma Net.fresh_gen (n : Net d) : ∀ᶠ a in gen, n.Fresh a :=
  eventually_all.mpr fun _ => gen_ne _

lemma net_avoiding (hd : 0 < d) (a : P) : ∃ n : Net d, n.Fresh a := by
  have : NeZero d.toNat := ⟨by omega⟩
  obtain ⟨t, ht, h, -⟩ :=
    exists_generic (Fin d.toNat) (gen_ne (red a)) gen_not_period
  exact ⟨⟨_, t, ht, by simp; omega⟩, fun i => (h i).symm⟩

lemma net_exists (hd : 0 < d) : Nonempty (Net d) :=
  (net_avoiding hd 0).nonempty

def Net.one (a : P) : Net 1 :=
  ⟨Unit, fun _ => a, fun _ _ _ => Subsingleton.elim .., by simp⟩

def Net.cons (n : Net d) {a} (ha : n.Fresh a) : Net (d+1) where
  ι := Option n.ι
  t i := i.elim a n.t
  inj := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (ha j h).elim
    · exact (ha i h.symm).elim
    · exact congrArg some (n.inj h)
  card := by simp [n.card]

lemma Net.cons_fresh (n : Net d) {a b} (ha : n.Fresh a) (hb : n.Fresh b)
    (h : red b ≠ red a) : (n.cons ha).Fresh b := by
  rintro (_|i)
  · exact h
  · exact hb i

abbrev Words (R : Type) [AddCommGroup R] [Module K0 R] := Submodule K0 (P → R)

variable {R : Type} [AddCommGroup R] [Module K0 R]

/-- Interpolation property in a given degree. -/
structure Fits (d : ℤ) (S : Words R) : Prop where
  interp (n : Net d) (x : n.ι → R) : ∃ f ∈ S, ∀ i, f (n.t i) = x i
  uniq (n : Net d) {f g} : f ∈ S → g ∈ S → (∀ i, f (n.t i) = g (n.t i)) → f = g

variable [Division] [TorsionData]

/-- Impose a zero. -/
def put (a : P) : (P → R) →ₗ[K0] P → R where
  toFun f s := thetaFn (s-a) • f s
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

@[simp] lemma put_apply (a : P) (f : P → R) (s : P) :
    put a f s = thetaFn (s-a) • f s := rfl

/-- Saturation. -/
def sat (S : P → Words R) (u : P) : Words R :=
  ⨅ a, (S (u-a)).comap (put a)

variable {S T : P → Words R} {u : P}

lemma mem_sat {f} : f ∈ sat S u ↔ ∀ a, put a f ∈ S (u-a) := by
  simp [sat]

variable [TorsionLaws]

lemma theta_self (a : P) : thetaFn (a-a) = 0 := theta_zero_iff.mpr (by simp)

lemma theta_gen (s : P) : ∀ᶠ a in gen, thetaFn (s-a) ≠ 0 :=
  (gen_sub' s).eventually theta_not_zero_gen

lemma uniq_sat (h : ∀ v, Fits (d+1) (S v)) (n : Net d) {f g}
    (hf : f ∈ sat S u) (hg : g ∈ sat S u)
    (he : ∀ i, f (n.t i) = g (n.t i)) :
    f = g := by
  funext s
  obtain ⟨a, ha, hne⟩ := (n.fresh_gen.and (theta_gen s)).exists
  have : put a f = put a g := by
    apply (h _).uniq (n.cons ha) (mem_sat.mp hf _) (mem_sat.mp hg _)
    rintro (_|i)
    · change put a f a = put a g a
      rw [put_apply, put_apply, theta_self, zero_smul, zero_smul]
    · change put a f (n.t i) = put a g (n.t i)
      rw [put_apply, put_apply, he]
  exact (smul_right_inj hne).mp (congrFun this s)

lemma saturated (hd : 0 < d) (h : Fits d (S u)) (h' : ∀ v, Fits (d+1) (T v))
    (hle : S u ≤ sat T u) : S u = sat T u := by
  refine le_antisymm hle fun f hf => ?_
  obtain ⟨n⟩ := net_exists hd
  obtain ⟨g, hg, he⟩ := h.interp n (fun i => f (n.t i))
  exact (uniq_sat h' n (hle hg) hf he) ▸ hg

section

variable (h : ∀ v, Fits (d+1) (S v)) (h' : ∀ v, Fits (d+1+1) (T v))
  (hle : ∀ v, S v ≤ sat T v)

/-- Interpolate with one prescribed zero. -/
structure Tail (S : P → Words R) (u : P) (n : Net d) (x : n.ι → R)
    (a : P) (f : P → R) : Prop where
  mem : f ∈ S (u-a)
  zero : f a = 0
  val (i) : f (n.t i) = thetaFn (n.t i - a) • x i

variable {n : Net d} {x : n.ι → R}

include h in
omit [TorsionLaws] in
lemma tail_exists (u : P) (x : n.ι → R) {a} (ha : n.Fresh a) :
    ∃ f, Tail S u n x a f := by
  obtain ⟨f, hf, he⟩ := (h (u-a)).interp (n.cons ha) (fun i : Option n.ι =>
    i.elim 0 (fun j => thetaFn (n.t j - a) • x j))
  exact ⟨f, hf, he none, fun i => he (some i)⟩

lemma put_tail {f : P → R} {a} (hm : put a f ∈ S (u-a))
    (he : ∀ i, f (n.t i) = x i) : Tail S u n x a (put a f) where
  mem := hm
  zero := by rw [put_apply, theta_self, zero_smul]
  val i := by rw [put_apply, he]

include h' hle in
lemma tail_cross {a b} (ha : n.Fresh a) (hb : n.Fresh b) (hne : red b ≠ red a)
    {f g} (hf : Tail S u n x a f) (hg : Tail S u n x b g) :
    put b f = put a g := by
  have hf' := mem_sat.mp (hle _ hf.mem) b
  have hg' := mem_sat.mp (hle _ hg.mem) a
  rw [sub_right_comm] at hg'
  apply (h' _).uniq ((n.cons ha).cons (n.cons_fresh ha hb hne)) hf' hg'
  rintro (_|(_|i))
  · change put b f b = put a g b
    rw [put_apply, put_apply, theta_self, hg.zero, zero_smul, smul_zero]
  · change put b f a = put a g a
    rw [put_apply, put_apply, theta_self, hf.zero, zero_smul, smul_zero]
  · change put b f (n.t i) = put a g (n.t i)
    rw [put_apply, put_apply, hf.val, hg.val, smul_comm]

include h' hle

/-- If generic interpolation gives the right value at `s`,
all fresh interpolants do as well. -/
lemma tail_all (s : P) (y : R)
    (hy : ∀ᶠ b in gen, ∃ g, Tail S u n x b g ∧ g s = thetaFn (s-b) • y)
    {a} (ha : n.Fresh a) {f} (hf : Tail S u n x a f) :
    f s = thetaFn (s-a) • y := by
  obtain ⟨b, hb, hne, ht, g, hg, he⟩ :=
    (n.fresh_gen.and ((gen_ne (red a)).and ((theta_gen s).and hy))).exists
  have := congrFun (tail_cross h' hle ha hb hne hf hg) s
  rw [put_apply, put_apply, he, smul_comm (thetaFn (s-a)), smul_right_inj ht] at this
  exact this

include h

lemma tail_glue (u : P) (x : n.ι → R) (s : P) :
    ∃ y : R, ∀ {a}, n.Fresh a → ∀ {f}, Tail S u n x a f → f s = thetaFn (s-a) • y := by
  obtain ⟨a, ha, ht⟩ := (n.fresh_gen.and (theta_gen s)).exists
  obtain ⟨f, hf⟩ := tail_exists h u x ha
  use (thetaFn (s-a))⁻¹ • f s
  exact tail_all h' hle _ _ (by
    filter_upwards [n.fresh_gen, gen_ne (red a)] with b hb hne
    obtain ⟨g, hg⟩ := tail_exists h u x hb
    have := congrFun (tail_cross h' hle ha hb hne hf hg) s
    refine ⟨g, hg, (smul_right_inj ht).mp ?_⟩
    rwa [smul_comm (thetaFn (s-a)), smul_inv_smul₀ ht, eq_comm])

lemma mem_sat_gen (hd : 0 < d) {f}
    (hf : ∀ᶠ a in gen, put a f ∈ S (u-a)) : f ∈ sat S u := by
  rw [mem_sat]
  intro a
  obtain ⟨m, ha⟩ := net_avoiding hd a
  obtain ⟨g, hg⟩ := tail_exists h u (fun i => f (m.t i)) ha
  have : g = put a f := by
    funext s
    apply tail_all h' hle _ _ _ ha hg
    exact hf.mono fun b hb => ⟨_, put_tail hb (fun _ => rfl), rfl⟩
  rw [← this]
  exact hg.mem

lemma fits_sat (hd : 0 < d) (u : P) : Fits d (sat S u) where
  uniq := uniq_sat h
  interp n x := by
    choose f hf using tail_glue h h' hle u x
    refine ⟨f, mem_sat_gen h h' hle hd ?_, fun i => ?_⟩
    · filter_upwards [n.fresh_gen] with a ha
      obtain ⟨g, hg⟩ := tail_exists h u x ha
      have : g = put a f := funext fun s => hf s ha hg
      rw [← this]
      exact hg.mem
    · obtain ⟨a, ha, ht⟩ := (n.fresh_gen.and (theta_gen (n.t i))).exists
      obtain ⟨g, hg⟩ := tail_exists h u x ha
      exact (smul_right_inj ht).mp ((hf _ ha hg).symm.trans (hg.val i))

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill
