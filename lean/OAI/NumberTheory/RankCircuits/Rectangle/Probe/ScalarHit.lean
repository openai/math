module
public import OAI.NumberTheory.RankCircuits.W.Slope
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Pays

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

variable {w : World S p α} {l : WLabel S} {a h : ℝ} {f : α → Ainf p}

lemma hit_def : w.Hit l a h f ↔
    ∀ V : Set l.F.M, IsCell V → V ⊆ l.U → ∀ b,
      (∀ q ∈ V, b ≤ a + q.fst*h) → W.Deep l.k b (w.proj l.F V f) :=
  Iff.rfl

lemma proj_smul (w : World S p α) (E : Frame S) (V : Set E.M)
    (t : Ainf p) (f : α → Ainf p) :
    w.proj E V (t • f) = W.scalar w.M.A t * w.proj E V f := by
  rw [map_smul, Algebra.smul_def]
  rfl

lemma hit_smul (hf : w.Hit l a h f) (t : Ainf p) : w.Hit l a h (t • f) := by
  rw [hit_def] at *
  intro V c s b d
  rw [proj_smul]
  exact (hf V c s b d).mul_left _


lemma hit_zero : w.Hit l a h 0 := by
  rw [hit_def]
  intro _ _ _ _ _
  rw [map_zero]
  exact W.deep_zero

lemma hit_empty (hz : l.k = 0) : w.Hit l a h f := by
  rw [hit_def, hz]
  exact fun _ _ _ _ _ => W.deep_empty

lemma hit_p : w.Hit l a h ((p.val : Ainf p) • f) ↔ w.Hit {l with k := l.k-1} a h f := by
  rcases l with ⟨_,_,_,_,(_|_)⟩
  · exact iff_of_true (hit_empty rfl) (hit_empty rfl)
  · simp only [hit_def,proj_smul,map_natCast,W.deep_p_mul,Nat.add_sub_cancel]

lemma hit_p_pow (n : ℕ) :
    w.Hit l a h ((p.val : Ainf p)^n • f) ↔ w.Hit {l with k := l.k-n} a h f := by
  induction n generalizing l with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_smul,hit_p,ih]; simp [Nat.sub_sub, add_comm]

lemma hit_teich {t : Ainf p} {g : ℝ} (ht : W.IsTeich t)
    (e : ‖W.ghost 0 t‖ = Real.exp (-g)) :
    w.Hit l a h (t • f) ↔ w.Hit l (a-g) h f := by
  simp only [hit_def,proj_smul,W.deep_scalar_mul ht e]
  constructor
  · intro d V c s b k
    simpa using d V c s (b+g) (fun q m => by linarith [k q m])
  · intro d V c s b k
    exact d V c s _ (fun q m => by linarith [k q m])
end OAI.NumberTheory.RankCircuits.WPrism
