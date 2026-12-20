module

public import OAI.NumberTheory.RankCircuits.World
public import OAI.NumberTheory.RankCircuits.Spectrum.Arena

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open scoped Pointwise
open Set

variable {S : Scene} {p : Nat.Primes} {α β : Type}

lemma PosBand.smul {F : Frame S} {U : Set F.M} (h : PosBand U) {t : ℝ}
    (ht : 0 < t) : PosBand (t • U) := by
  obtain ⟨a,b,ha,hb⟩ := h
  refine ⟨t*a,t*b,mul_pos ht ha, ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨mul_lt_mul_of_pos_left (hb hq).1 ht,
    mul_lt_mul_of_pos_left (hb hq).2 ht⟩

lemma PosBand.window {F : Frame S} {U : Set F.M} (h : PosBand U) (hu : IsCell U) :
    F.Window U := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨hu, ⟨a, max (a+1) b, ha,
    lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩,
    fun _ hx => ⟨(hb hx).1,lt_of_lt_of_le (hb hx).2 (le_max_right _ _)⟩⟩


namespace WLabel

variable (p : Nat.Primes)

private def con (c : Cp p) : Word S (Cp p) α := .leaf fun _ => c

private def power (w : Word S (Cp p) α) : ℕ → Word S (Cp p) α
  | 0 => con p 1
  | n+1 => .mul (power w n) w

private lemma eval_con (X : World S p α) (c) :
    X.x.eval (con p c) = algebraMap (Cp p) X.M.A c :=
  X.x.val.commutes c

private lemma eval_power (X : World S p α) (w) (n : ℕ) :
    X.x.eval (power p w n) = X.x.eval w ^ n := by
  induction n <;> simp_all [power,pow_succ,Model.Symbol.eval, eval_con]

def sensorWord (F : Frame S) (U : Set F.M) (h : IsCell U) :
    ℕ → ℤ → Word S (Cp p) (Ainf p)
  | 0, j => .cut F (((p.val : ℝ)^j) • U)
      (h.smul (Model.scale_pos p j)) (.leaf (W.ghost j))
  | n+1, j => .mul (con p (p.val : Cp p)⁻¹)
      (.add (sensorWord F U h n j)
        (.mul (con p (-1)) (power p (sensorWord F U h n (j + -1)) p.val)))

lemma eval_word (X : World S p (Ainf p)) (F : Frame S) (U : Set F.M) (h : IsCell U)
    (n : ℕ) (j : ℤ) :
    X.x.eval (sensorWord p F U h n j) =
      W.ghost j (W.D^[n] (X.proj F U id)) := by
  induction n generalizing j with
  | zero =>
    simp [sensorWord,Model.Symbol.eval,World.proj, X.M.ghost_e F h, X.x.ghost_wval]

  | succ n ih =>
    simp [sensorWord,Model.Symbol.eval,eval_con,eval_power,ih,Function.iterate_succ_apply']
    rw [W.ghost_eq _ (W.D _),W.seq_D,W.ghost_eq,W.ghost_eq]
    simp [W.delta, W.shift,Algebra.smul_def,sub_eq_add_neg]

variable (l : WLabel S)

/-- Eligibility: the range where the compiled test implements the W test. -/
@[expose] def Ready (j : ℤ) (h d : ℝ) :=
  ∀ q ∈ l.U, (p.val : ℝ)^j * (h + q.fst * d) ≤ Real.log p.val

variable {p}

/-- One of the compiled operand tests. -/
@[expose] def test (f : α → Ainf p) (j : ℤ) (c h d : ℝ) (n : ℕ) :
    ATest S (Cp p) α where
  F := l.F
  U := ((p.val : ℝ)^j) • l.U
  window := (l.pos.smul (Model.scale_pos p j)).window (l.cell.smul (Model.scale_pos p j))
  center := c
  word := (sensorWord p l.F l.U l.cell n j).map f
  h := (p.val : ℝ)^j * h
  d := d

def compile (f : α → Ainf p) (j : ℤ) (c h d : ℝ) : Multiset (ATest S (Cp p) α) :=
  (Multiset.range l.k).map (l.test f j c h d)


variable (f : α → Ainf p) (j : ℤ) (c h d : ℝ)

lemma mem_compile (t) : t ∈ l.compile f j c h d ↔ ∃ n < l.k, t = l.test f j c h d n := by
  simp [compile,eq_comm]

lemma compile_pull (x : β → α) :
    (l.compile f j c h d).map (ATest.pull x) = l.compile (f ∘ x) j c h d := by
  unfold compile
  rw [Multiset.map_map]
  congr 1
  ext n
  simp [ATest.pull,test,Word.map_map]

lemma compile_shift (a : ℝ) :
    (l.compile f j c h d).map (ATest.shift a) = l.compile f j (c+a) h d := by
  unfold compile
  rw [Multiset.map_map]
  rfl

lemma compile_held {K : Type} [Field K] (C : Config S K α)
    (hf : C.Holds (S.core c) f) :
    ∀ t ∈ l.compile f j c h d, t.Held C := by
  intro t ht
  obtain ⟨n,_,rfl⟩ := (mem_compile ..).mp ht
  simp only [test,ATest.Held,Word.all_map]
  exact Word.all_of_forall (fun g _ _ h => congrArg g (hf h)) _

lemma compile_mix (t h₀ h₁ d₀ d₁ : ℝ) :
    ATest.Mix t (l.compile f j c h₀ d₀) (l.compile f j c h₁ d₁)
      (l.compile f j c ((1-t)*h₀+t*h₁) ((1-t)*d₀+t*d₁)) := by
  unfold compile
  generalize Multiset.range l.k = ns
  induction ns using Multiset.induction_on with
  | empty => simpa using ATest.Mix.refl _

  | @cons n ns ih =>
    simp only [Multiset.map_add, Multiset.map_singleton, ← Multiset.singleton_add]
    refine ATest.Mix.add ?_ ih
    unfold test
    rw [show (p.val : ℝ)^j * ((1-t)*h₀+t*h₁) =
      (1-t)*((p.val : ℝ)^j*h₀)+t*((p.val : ℝ)^j*h₁) by ring]
    exact .test

open Filter Topology

lemma eventually_ready (p : Nat.Primes) (l : WLabel S) (h d : ℝ) :
    ∀ᶠ j in atBot, l.Ready p j h d := by
  obtain ⟨a,b,_,hb⟩ := l.pos
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have g : Tendsto (fun j : ℤ => (p.val : ℝ)^j) atBot (𝓝 0) := by
    simp_rw [← Real.rpow_intCast]
    exact (tendsto_rpow_atBot_of_base_gt_one _ hp).comp (tendsto_intCast_atBot_iff.mpr tendsto_id)
  have e (x : ℝ) : ∀ᶠ j : ℤ in atBot, (p.val : ℝ)^j * (h + x*d) ≤ Real.log p.val :=
    (g.mul_const (h+x*d)).eventually (ge_mem_nhds (by simpa using Real.log_pos hp))
  filter_upwards [e a,e b] with j ja jb
  intro q hq
  rcases le_total d 0 with hd|hd
  · apply le_trans _ ja
    gcongr 2
    exact mul_le_mul_of_nonpos_right (hb hq).1.le hd
  · apply le_trans _ jb
    gcongr
    exact (hb hq).2.le


end WLabel

end OAI.NumberTheory.RankCircuits.Spectrum
