module

import Mathlib.LinearAlgebra.Dual.Lemmas

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualRational
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar

/-!
# A finite family of generating tori

Choose an array of cocharacters, in rows (for each label) of a fixed
length (for Frobenius shifts). Conjugate each row by each of finitely
many samples. Form a word by multiplying all the rows, one torus per
row, and allow powering (convolution).

The number of samples is fixed; they interpolate downstairs for
conjugation on matrices. This is an algebraic requirement we can meet
in large characteristic using only degree-two residual density
(`sample`). The choices here need **not** be effective; later we use
uniform incidence certificates across all valid choices.

Over the residue field the resulting tori on rational points (using
the twisted product parameterization) can be arranged to map to a
desired subgroup downstairs. We shall apply Lang-Weil upper bounds in
the incidence criterion `discharge`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Residual

open Groups Matrix Set

/-! ### Degree-two samples -/

def count (n : Type) [Fintype n] := Fintype.card n ^ 4 + 1

instance {n : Type} [Fintype n] : NeZero (count n) := ⟨Nat.succ_ne_zero _⟩

abbrev Samples (n : Type) [Fintype n] := Fin (count n)

variable {n : Type} [Fintype n] [DecidableEq n] {G : Model n} (c : Cover G)
  {K : Type} [Field K]

def ad (g : GL n K) (M : Matrix n n K) := g.val * M * g⁻¹.val


def SamplesAd (s : Samples n → GL (Fin c.m) K) : Prop :=
  (∀ j, s j ∈ c.H.pts K) ∧
  ∀ g ∈ G.pts K, ∃ a : Samples n → K, ∀ M,
    ∑ j, a j • ad (c.q (s j)) M = ad g M

abbrev Quad (n : Type) := n × n × n × n

def quad (g : GL n K) : Quad n → K := fun (i,j,k,l) => g.val i j * g⁻¹.val k l


theorem ad_apply (g : GL n K) (M : Matrix n n K) (i l : n) :
    ad g M i l = ∑ k, ∑ j, quad g (i,j,k,l) * M j k := by
  simp only [ad, Matrix.mul_apply, Finset.sum_mul, quad]
  simp_rw [mul_right_comm _ (M _ _)]

theorem ad_interpolate {ι : Type} [Fintype ι] (a : ι → K) (s : ι → GL n K) (g : GL n K)
    (h : ∑ r, a r • quad (s r) = quad g) (M : Matrix n n K) :
    ∑ r, a r • ad (s r) M = ad g M := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.smul_apply, ad_apply, smul_eq_mul, Finset.mul_sum,
    ← h, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp [mul_assoc]


open MvPolynomial

theorem exists_quad_poly (f : (Quad n → K) →ₗ[K] K) :
    ∃ P : MvPolynomial (Bool × n × n) K,
      P.totalDegree ≤ 2 ∧ ∀ g, eval (glEntries g) P = f (quad g) := by
  let e (x : Quad n) : Quad n → K := Pi.single x 1
  let q : Quad n → MvPolynomial (Bool × n × n) K :=
    fun (i,j,k,l) => X (false,i,j) * X (true,k,l)
  refine ⟨∑ x, q x * C (f (e x)), ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
    rcases x with ⟨i,j,k,l⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact (totalDegree_mul _ _).trans (by simp)
  · intro g
    have hq : ∑ x, quad g x • e x = quad g := by
      ext x
      simp [e, Pi.single_apply]
    rw [← hq, map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i,j,k,l⟩ -
    simp only [q, map_mul, eval_X, eval_C, map_smul, smul_eq_mul]
    rfl

def DenseTwo (G : Model n) {Γ : Type} (ρ : Γ → GL n K) : Prop :=
  ∀ P : MvPolynomial (Bool × n × n) K, P.totalDegree ≤ 2 →
    (∀ a, eval (glEntries (ρ a)) P = 0) →
    ∀ g ∈ G.pts K, eval (glEntries g) P = 0


variable {c}

theorem DenseTwo.quad_mem {Γ : Type} {ρ : Γ → GL n K} (h : DenseTwo G ρ)
    {g} (hg : g ∈ G.pts K) :
    quad g ∈ Submodule.span K (range (quad ∘ ρ)) := by
  by_contra he
  obtain ⟨f,hf,hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  obtain ⟨P,hd,he⟩ := exists_quad_poly f
  refine hf ((he g).symm.trans (h P hd (fun a => ?_) g hg))
  rw [he, ← Submodule.mem_bot K, ← hv]
  exact Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self a))

theorem sample_span {Γ V : Type} [Nonempty Γ] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : Γ → V) {d : ℕ} (hd : Module.finrank K V ≤ d) :
    ∃ j : Fin d → Γ, Submodule.span K (range u) ≤ Submodule.span K (range (u ∘ j)) := by
  let m := Module.finrank K (Submodule.span K (range u))
  have hm : m ≤ d := (Submodule.finrank_le _).trans hd
  obtain ⟨v,hv,he,-⟩ := Submodule.exists_fun_fin_finrank_span_eq K (range u)
  choose w hw using hv
  let j (i : Fin d) := if h : i.val < m then w ⟨i.val,h⟩ else Classical.ofNonempty
  refine ⟨j, le_trans he.ge (Submodule.span_mono (range_subset_iff.mpr ?_))⟩
  intro i
  refine ⟨i.castLE hm, ?_⟩
  simpa [j, show i.val < m from i.isLt] using hw i


theorem sample (hc : c.Isogeny K) {Γ : Type} [Nonempty Γ] (ρ : Γ → GL n K)
    (hρ : ∀ a, ρ a ∈ G.pts K) (hd : DenseTwo G ρ) :
    ∃ s, SamplesAd c s ∧ ∀ j, c.q (s j) ∈ range ρ := by
  have hd' : Module.finrank K (Quad n → K) ≤ count n := by
    simp [Quad, count, pow_succ, mul_assoc]
  obtain ⟨j,hj⟩ := sample_span (quad ∘ ρ) hd'
  choose s hs hq using (fun i => hc.surj (hρ (j i)))
  refine ⟨s, ⟨hs, ?_⟩, fun i => ⟨j i, (hq i).symm⟩⟩
  intro g hg
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hj (hd.quad_mem hg))
  exact ⟨a, ad_interpolate _ _ _ (by simp_rw [hq]; exact ha)⟩


/-! ### Word of tori -/

def seqProd {d : ℕ} {M : Type} [Monoid M] (f : Fin d → M) :=
  (List.ofFn f).prod

theorem seqProd_mem {d : ℕ} {M : Type} [Group M] {H : Subgroup M} {f : Fin d → M}
    (h : ∀ i, f i ∈ H) : seqProd f ∈ H :=
  H.list_prod_mem (by simpa)

theorem seqProd_one {d : ℕ} {M : Type} [Monoid M] {f : Fin d → M}
    (h : ∀ i, f i = 1) : seqProd f = 1 :=
  List.prod_eq_one (by simpa)

theorem seqProd_single {d : ℕ} {M : Type} [Monoid M] {f : Fin d → M} (i : Fin d)
    (h : ∀ j, j ≠ i → f j = 1) : seqProd f = f i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [seqProd,List.ofFn_succ,List.prod_cons]
    change f 0 * seqProd (fun i => f i.succ) = f i
    cases i using Fin.cases with
    | zero => rw [seqProd_one (fun j => h _ (Fin.succ_ne_zero j)), mul_one]
    | succ i =>
      rw [h _ (Fin.succ_ne_zero i).symm, one_mul]
      exact ih i (fun j hj => h _ (Fin.succ_injective _ |>.ne hj))


abbrev Rows (m a b : ℕ) (K : Type) [Field K] :=
  Fin a → Fin b → Cochar (Fin m) K

abbrev Slot (n : Type) [Fintype n] (a : ℕ) :=
  Fin a × Samples n

abbrev Domain (n : Type) [Fintype n] (a b : ℕ) (K : Type) [Field K] :=
  Slot n a → Fin b → Kˣ

variable {a b : ℕ}

structure Family (c : Cover G) (a b : ℕ) (K : Type) [Field K] where
  rows : Rows c.m a b K
  samples : Samples n → GL (Fin c.m) K

def row {m : ℕ} (r : Fin b → Cochar (Fin m) K) (x : Fin b → Kˣ) : GL (Fin m) K :=
  seqProd fun k => (r k).hom (x k)

def IsConjugate (G : Model n) (μ ν : Cochar n K) : Prop :=
  ∃ g ∈ G.pts K, ∀ t, ν.hom t = g * μ.hom t * g⁻¹

namespace Family

variable (f : Family c a b K)

structure Valid [NeZero b] (labels : Fin a → Cochar (Fin c.m) K) : Prop where
  samples : SamplesAd c f.samples
  mem (i k x) : (f.rows i k).hom x ∈ c.H.pts K
  matches_row (i) : IsConjugate c.H (labels i) (f.rows i 0)

def slot (s : Slot n a) (x : Fin b → Kˣ) :=
  f.samples s.2 * row (f.rows s.1) x * (f.samples s.2)⁻¹

def word (x : Domain n a b K) :=
  seqProd fun i => seqProd fun j => f.slot (i,j) (x (i,j))


def wordN (N : ℕ) (x : Fin N → Domain n a b K) :=
  seqProd fun r => f.word (x r)

section
omit [DecidableEq n]

theorem slot_one (s) : f.slot s 1 = 1 := by
  rw [slot, row, seqProd_one, mul_one, mul_inv_cancel]
  exact fun _ => map_one _

theorem word_one : f.word 1 = 1 :=
  seqProd_one fun _ => seqProd_one fun _ => f.slot_one _

def axis (i : Fin a) (j : Samples n) (k : Fin b) (t : Kˣ) : Domain n a b K :=
  fun s r => if s = (i,j) ∧ r = k then t else 1

theorem axis_one (i : Fin a) (j : Samples n) (k : Fin b) : axis i j k (1 : Kˣ) = 1 := by
  funext s r
  simp [axis]

theorem word_axis (i : Fin a) (j : Samples n) (k : Fin b) (t : Kˣ) :
    f.word (axis i j k t) = f.samples j * (f.rows i k).hom t * (f.samples j)⁻¹ := by
  have h (s) (hs : s ≠ (i,j)) : axis i j k t s = 1 := by
    funext r; simp [axis, hs]
  rw [word, seqProd_single i]
  · rw [seqProd_single j]
    · rw [slot,row,seqProd_single k]
      · simp [axis]
      · intro r hr
        simp [axis, hr]
    · intro j' hj
      rw [h _ (by simpa), slot_one]
  · intro i' hi
    refine seqProd_one fun _ => ?_
    rw [h _ (by simp [hi]), slot_one]


end

variable {f}

theorem Valid.word_mem [NeZero b] {labels} (hv : f.Valid labels)
    (hc : c.IsHom K) (x) : f.word x ∈ c.H.pts K := by
  apply hc.source.mem.mp
  refine seqProd_mem fun i => seqProd_mem fun j => ?_
  have hj := hc.source.mem.mpr (hv.samples.1 j)
  exact mul_mem (mul_mem hj (seqProd_mem fun _ => hc.source.mem.mpr (hv.mem _ _ _))) (inv_mem hj)

end Family

/-! ### Word in affine coordinates -/

abbrev Var (n : Type) [Fintype n] (a b N : ℕ) := Fin N × Slot n a × Fin b

variable {N : ℕ}

def parse (T : GL (Fin b) K) (x : Var n a b N → K) (r : Fin N) (s : Slot n a) : Fin b → K :=
  T.val *ᵥ (fun k => x (r,s,k))

def unitize (t : K) : Kˣ :=
  open Classical in if h : t = 0 then 1 else Units.mk0 t h

def decoded (T : GL (Fin b) K) (x : Var n a b N → K) : Fin N → Domain n a b K :=
  fun r s k => unitize (parse T x r s k)



def encoded (T : GL (Fin b) K) (x : Fin N → Domain n a b K) : Var n a b N → K :=
  fun (r,s,k) => (T⁻¹.val *ᵥ (fun l => x r s l)) k

theorem unitize_coe (t : Kˣ) : unitize (t : K) = t := by
  rw [unitize, dite_eq_right t.ne_zero]
  exact Units.ext rfl

theorem unitize_pow (t : K) (m : ℕ) : unitize (t^m) = unitize t ^ m := by
  rcases m with _|m
  · simpa using unitize_coe (1 : Kˣ)
  by_cases ht : t = 0
  · simp [ht, unitize]
  rw [unitize, unitize, dite_eq_right (pow_ne_zero _ ht), dite_eq_right ht]
  exact Units.ext rfl

omit [DecidableEq n] in
theorem decoded_encoded (T : GL (Fin b) K) (x : Fin N → Domain n a b K) :
    decoded T (encoded T x) = x := by
  funext r s k
  simp [decoded, parse, encoded, mulVec_mulVec, unitize_coe]

def script (f : Family c a b K) (T : GL (Fin b) K) (N : ℕ) (x : Var n a b N → K) :=
  f.wordN N (decoded T x)


/-! ### On rational points -/

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [DecidableEq n] [Fact p.Prime] [CharP K p] in
theorem decoded_twist {T : GL (Fin b) K} (ht : Twists p T) {x : Var n a b N → K}
    (hx : x ∈ Grid p _) (r) (s) :
    ∃ t : Kˣ, t ^ p ^ b = t ∧ decoded T x r s = fun k => t ^ p ^ k.val := by
  obtain ⟨t, h₁,h₂⟩ := ht (fun k => x (r,s,k)) (fun _ => hx _)
  refine ⟨unitize t, by rw [← unitize_pow, h₁], ?_⟩
  funext k
  rw [decoded, parse, h₂, unitize_pow]

variable (p)

def tameRow {m : ℕ} (r : Fin b → Cochar (Fin m) K) (t : Kˣ) :=
  row r (fun k => t ^ p ^ k.val)


omit [Fact p.Prime] [CharP K p] in
theorem tameRow_mem (h : c.IsHom K) {r : Fin b → Cochar (Fin c.m) K}
    (hmem : ∀ k x, (r k).hom x ∈ c.H.pts K) (t) :
    tameRow p r t ∈ c.H.pts K :=
  h.source.mem.mp (seqProd_mem fun _ => h.source.mem.mpr (hmem _ _))

theorem seqProd_pow {d : ℕ} {M : Type} [Monoid M] (u : Fin d → M)
    (h : ∀ i j, Commute (u i) (u j)) (m : ℕ) :
    seqProd u ^ m = seqProd (fun i => u i ^ m) := by
  induction d with
  | zero => simp [seqProd]
  | succ d ih =>
    have hc : Commute (u 0) (seqProd (fun i => u i.succ)) :=
      Commute.list_prod_right _ _ (by simp; exact fun i => h ..)
    simp only [seqProd, List.ofFn_succ, List.prod_cons]
    exact (hc.mul_pow m).trans (congrArg (u 0 ^ m * ·)
      (ih (fun i => u i.succ) (fun i j => h i.succ j.succ)))


/-- Tame-row condition in characteristic p. -/
structure Allowed (c : Cover G) (r : Fin b → Cochar (Fin c.m) K)
    (S : Subgroup (GL n K)) : Prop where
  mem (k x) : (r k).hom x ∈ c.H.pts K
  commute (i j s t) : Commute ((r i).hom s) ((r j).hom t)
  fixed (t) : t ^ p ^ b = t → fr p (tameRow p r t) = tameRow p r t
  target_mem (t) : t ^ p ^ b = t → c.q (tameRow p r t) ∈ S

variable {p} [NeZero b] {S : Subgroup (GL n K)}

theorem Allowed.tame_target {r} (hr : Allowed (b := b) p c r S) (h : c.IsHom K)
    {t : Kˣ} (ht : t ^ p ^ b = t) : tameRow p r t ∈ target p h S := by
  have hb : 1 ≤ p ^ b := pow_pos (Fact.out : p.Prime).pos _
  have hm : (p^b-1).Coprime p :=
    ((Nat.coprime_self_sub_right hb).mpr (Nat.coprime_one_right _)).symm.of_dvd_right
      (dvd_pow_self _ (NeZero.ne b))
  refine mem_target p h (tameRow_mem _ h hr.mem t) (hr.fixed t ht) (hr.target_mem t ht) hm ?_
  have he : t ^ (p^b-1) = 1 := by
    apply mul_right_cancel (b := t)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hb, ht]
  rw [tameRow, row, seqProd_pow _ (fun _ _ => hr.commute ..)]
  refine seqProd_one fun _ => ?_
  rw [← map_pow, pow_right_comm, he, one_pow, map_one]


theorem script_target (f : Family c a b K) (hc : c.Isogeny K)
    (hr : ∀ i, Allowed p c (f.rows i) S)
    (hs : ∀ j, f.samples j ∈ c.H.pts K)
    (hf : ∀ j, fr p (c.q (f.samples j)) = c.q (f.samples j))
    (hn : ∀ j, ∀ z ∈ S, c.q (f.samples j) * z * (c.q (f.samples j))⁻¹ ∈ S)
    {T} (ht : Twists p T) :
    MapsTo (script f T N) (Grid p _) (target p hc.toIsHom S) := by
  intro x hx
  refine seqProd_mem fun r => seqProd_mem fun i => seqProd_mem fun j =>
    conj_mem_target p hc (hs j) (hf j) (hn j) ?_
  obtain ⟨t,he,hx'⟩ := decoded_twist ht hx r (i,j)
  rw [hx']
  exact (hr i).tame_target hc.toIsHom he

def Weights {m : ℕ} (r : Rows m a b K) (labels : Fin a → Cochar (Fin m) K) : Prop :=
  ∀ i j, (r i j).1 = (labels i).1

/-- The two effective point-count bounds needed, isolated here for
proving the implication independently of how Lang-Weil is implemented. -/
def Estimates (p : ℕ) (c : Cover G) (b : ℕ) [NeZero b]
    (labels : Fin a → Cochar (Fin c.m) K) : Prop :=
  ∀ f : Family c a b K, Weights f.rows labels → f.Valid labels →
  ∀ T : GL (Fin b) K, ∃ (N d e : ℕ) (P : MvPolynomial (Var n a b N) K),

    e + d = 2 * Fintype.card (Var n a b N) ∧ P ≠ 0 ∧ 10 * P.totalDegree ≤ p ∧
    Bound p e (double (principal P) (script f T N)) ∧
    Bound p d (glEntries '' c.H.pts K)

theorem generate [IsAlgClosed K] (hp : 3 ≤ p)
    (hc : c.Isogeny K) {labels : Fin a → Cochar (Fin c.m) K}
    (he : Estimates p c b labels)
    {Γ : Type} [Nonempty Γ] (ρ : Γ → GL n K)
    (hρ : ∀ g, ρ g ∈ rp p G)
    (hd : DenseTwo G ρ)
    (hn : ∀ g, ∀ z ∈ S, ρ g * z * (ρ g)⁻¹ ∈ S)
    (ha : ∀ i, ∃ r : Fin b → Cochar (Fin c.m) K, Allowed p c r S ∧
      IsConjugate c.H (labels i) (r 0) ∧ ∀ j, (r j).1 = (labels i).1) :
    (projHom p hc.toIsHom).range ≤ core p S := by
  choose r ha hlabel hw using ha
  obtain ⟨s,hs,hs'⟩ := sample hc ρ (fun g => hc.target.mem.mp (hρ g).1) hd
  obtain ⟨T,ht⟩ := exists_twist (K := K) p (NeZero.pos b) hp
  let f : Family c a b K := ⟨r,s⟩
  obtain ⟨N,d,e,P,hde,hP,hdeg,hz,hg⟩ :=
    he f hw ⟨hs,fun i => (ha i).mem,hlabel⟩ T

  choose g hg' using hs'
  have hq (j) : c.q (f.samples j) = ρ (g j) := (hg' j).symm
  refine discharge p hc.toIsHom hde hP hdeg
    (fun _ hx => script_target f hc ha hs.1 ?_ ?_ ht hx.2) hz hg
  · intro j
    rw [hq]
    exact (hρ (g j)).2
  · intro j
    rw [hq]
    exact hn (g j)

end OAI.NumberTheory.Transcendence.MumfordTate.J.Residual
