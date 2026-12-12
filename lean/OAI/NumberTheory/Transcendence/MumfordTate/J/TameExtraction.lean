module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameInterpolation
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameLift
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameTests

/-!
# Finishing the interpolation

Assuming the digit estimate for the base representation and for the finite
family of test representations, we interpolate and use the tests to identify
the first cocharacter.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Tame

open Matrix Groups

variable {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
variable {G : Model n}

section

variable {k : Type} [Field k]
variable {p m D : ℕ} {ζ : kˣ} {T : GL n k} {ν : Cochar n k}

namespace Interpolates

variable (hi : Interpolates p m ζ D T ν) (t : kˣ)
include hi

theorem entries (e) :
    Joined p m ζ t D (fun a => glEntries (T ^ a) e) (glEntries (ν.hom t) e) := by
  rcases e with ⟨_ | _, i, j⟩
  · exact hi.joined t i j
  · exact hi.joined_inv t i j

theorem letters_joined (e) :
    Joined p m ζ t D (fun a => letters (T ^ a) e) (letters (ν.hom t) e) := by
  rcases e with _ | e
  · exact Joined.const _
  · exact hi.entries t e

theorem mem (hG : G.IsGroup k) (hT : T ∈ G.pts k)
    (ok : ∀ f ∈ G.eqns, RangeOK p m ζ (f.totalDegree * D)) :
    ν.hom t ∈ G.pts k := by
  intro f hf
  have van (a : ℕ) : f.eval₂ (algebraMap ℤ k) (glEntries (T ^ a)) = 0 :=
    hG.mem.mp ((G.group k).pow_mem (hG.mem.mpr hT) a) f hf
  have h := Joined.eval₂ f (algebraMap ℤ k) (g := fun a => glEntries (T ^ a))
    (hi.entries t)
  simp only [van] at h
  exact h.unique (.const _) (ok f hf)

theorem eval {d} (r : Test n l d k) (i j) :
    Joined p m ζ t (d * D) (fun a => r.eval (T ^ a) i j) (r.eval (ν.hom t) i j) := by
  simp only [Test.eval, of_apply]
  refine Joined.sum (fun b _ => Joined.mul_left ?_ _)
  rw [show d * D = ∑ _ : Fin d, D by simp]
  exact Joined.prod (fun _ _ => hi.letters_joined t _)

theorem passes {μ : Cochar n k} {d} {r : Test n l d k} {w : l → ℤ}
    (hv : r.Valid w G μ) (hT : T ∈ G.pts k)
    (matchT : Matches p m ζ D (hv.gl hT) w)
    {E : ℕ} (ok : RangeOK p m ζ E) (hE : D ≤ E) (hd : d * D ≤ E) :
    r.Passes w ν := by
  obtain ⟨B, hB⟩ := matchT
  refine ⟨B, fun t => ?_⟩
  ext i j
  have h := hi.eval t r i j
  simp only [hv.pow hT] at h
  exact (h.mono hd).unique ((hB.joined t i j).mono hE) ok

end Interpolates
end

variable {p : Nat.Primes} {m D E b : ℕ} {ζ : (kbar p)ˣ}
variable {μ : Cochar n (kbar p)} {T : GL n (kbar p)}
variable {s : Signature} {r : s.Family n (kbar p)}
variable {I : Subgroup (GL n (kbar p))}

theorem extract
    (sep : s.Separates r G μ)
    (ok : RangeOK p.val m ζ E)
    (hm : p.val ^ b = m + 1)
    (hE : D ≤ E)
    (heq : ∀ f ∈ G.eqns, f.totalDegree * D ≤ E)
    (hdeg : ∀ i, s.degree i * D ≤ E)
    (hT : T ∈ G.pts (kbar p))
    (fixed : GeneralLinearGroup.map (frobenius _ p.val) T = T)
    (base : Matches p.val m ζ D T μ.1)
    (tests : ∀ i, Matches p.val m ζ D ((sep.valid i).gl hT) (s.weights i))
    (hI : T ∈ I)
    (gen : ∀ x ∈ I, ∃ a : ℕ, ∃ y ∈ I,
      x = T ^ a * y ∧ ∃ k : ℕ, y ^ p.val ^ k = 1) :
    ∃ ν, Below G p b I μ ν := by
  obtain ⟨B, h⟩ := base
  obtain ⟨comm, period, eq⟩ := h.reconstruct (ok.of_le hE) fixed hm
  refine ⟨_, ?_, comm, period, ?_, ?_⟩
  · exact sep.detects B
      (fun t => h.mem t sep.group hT (fun f hf => ok.of_le (heq _ hf)))
      (fun i => h.passes (sep.valid i) hT (tests i) ok hE (hdeg i))
  · intro x hx
    have hx' : x ^ m = 1 := mul_right_cancel (b := x) (by rw [one_mul, ← pow_succ, ← hm, hx])
    have : NeZero m := ⟨ok.pos.ne'⟩
    obtain ⟨a, _, ha⟩ := ok.primitive.eq_pow_of_mem_rootsOfUnity hx'
    rw [← ha, comm.frProd_pow, eq]
    exact I.pow_mem hI a
  · intro x hx
    obtain ⟨a, y, hy, ex, pow⟩ := gen x hx
    exact ⟨ζ ^ a, by rw [pow_right_comm, hm, pow_succ, ok.primitive.pow_eq_one, one_mul], y, hy,
      by rw [comm.frProd_pow, eq]; exact ex, pow⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J.Tame
