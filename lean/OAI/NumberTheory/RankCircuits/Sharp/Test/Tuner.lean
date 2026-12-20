module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Radio
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Microscope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum NumberField

namespace Radio

/-- Extending a signal homomorphism to fields of coefficients. -/
lemma extendEval {O K α A : Type*} [CommRing O] [Field K] [Finite α]
    [CommRing A] [Algebra K A]
    (ι : O →+* K) (s : (α → O) →+* A)
    (hs : ∀ x, s (fun _ => x) = algebraMap K A (ι x)) :
    ∃ e : (α → K) →ₐ[K] A, ∀ x : α → O, e (ι ∘ x) = s x := by
  classical
  let := Fintype.ofFinite α
  let d (i j : α) : O := if i = j then 1 else 0
  let f (x : α → K) := ∑ i, x i • s (d i)
  have const (c : K) : f (fun _ => c) = algebraMap K A c := by
    have one : ∑ i, d i = 1 := by ext j; simp [d]
    simp only [f, ← Finset.mul_sum, ← map_sum,one,map_one, Algebra.smul_def,mul_one]
  have eval (x : α → K) (j : α) : f x * s (d j) = x j • s (d j) := by
    have key (i) : d i * d j = if i = j then d j else 0 := by
      ext k
      by_cases h : j = k
      · subst k; by_cases g : i = j <;> simp [d,g]
      · split <;> simp [d,h]
    simp [f, Finset.sum_mul, ← map_mul,key, apply_ite s]

  let e : (α → K) →ₐ[K] A :=
    { toFun := f
      map_one' := (const 1).trans (map_one _)
      map_zero' := (const 0).trans (map_zero _)
      map_add' := by simp [f, add_smul, Finset.sum_add_distrib]
      map_mul' x y := by
        change _ = f x * ∑ i, y i • s (d i)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_smul_comm, eval, smul_smul,Pi.mul_apply,mul_comm (y i)]
      commutes' := const }
  exact ⟨e, fun x => by
    have z : ∑ i, (fun _ => x i) * d i = x := by ext j; simp [d]
    change f _ = _
    simp only [f, Function.comp_apply,Algebra.smul_def, ← hs, ← map_mul, ← map_sum,z]⟩

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

def R : Stage K := Microscope.lens u.spectrum u.T

def embed : u.B →+* u.R.A :=
  (Microscope.embed u.spectrum u.T).toRingHom.comp u.inc

lemma embed_inj : Function.Injective u.embed :=
  (Microscope.embed_inj _ _).comp u.inc_inj

lemma embed_e (F : Frame S) (U : Set F.M) (x : u.B) :
    u.R.p.e F U (u.embed x) = u.embed (u.w.M.oe F U x) :=
  (Microscope.embed_e ..).trans (congrArg _ (u.spectrum_inc ..))

lemma embed_ofR (b : 𝓞 K) :
    u.embed (Over.ofR _ b) = algebraMap K u.R.A (b : K) := by
  change Microscope.embed u.spectrum u.T (u.inc _) = _
  rw [u.inc_ofR]
  exact AlgHom.commutes ..

lemma has_tuner : ∃ e : (α → K) →ₐ[K] u.R.A,
    ∀ x : α → 𝓞 K, e (fun a => x a) = u.embed (u.w.signal x) :=
  extendEval (algebraMap (𝓞 K) K) (u.embed.comp u.w.signal)
    (fun x => (congrArg u.embed (u.w.signal_const x)).trans (u.embed_ofR x))

def tune := u.has_tuner.choose

/-- Hear integral signals. Definitionally tune precomposed with О ⟶ K. -/
def hear : (α → 𝓞 K) →+* u.R.A :=
  u.tune.toRingHom.comp
    (RingHom.pi fun a => (algebraMap (𝓞 K) K).comp (Pi.evalRingHom _ a))

lemma tune_eq (x : α → 𝓞 K) : u.tune (fun a => x a) = u.hear x := rfl

lemma hear_eq (x : α → 𝓞 K) : u.hear x = u.embed (u.w.signal x) :=
  u.has_tuner.choose_spec x

lemma e_hear (F : Frame S) (U : Set F.M) (x : α → 𝓞 K) :
    u.R.p.e F U (u.hear x) = u.embed (u.w.M.oe F U (u.w.signal x)) := by
  rw [hear_eq,embed_e]

lemma hear_const (x : 𝓞 K) :
    u.hear (fun _ => x) = algebraMap K u.R.A (x : K) :=
  (u.tune.commutes (x : K))

lemma hear_smul (c : 𝓞 K) (x : α → 𝓞 K) :
    u.hear (fun a => c * x a) = (c : K) • u.hear x := by
  rw [Algebra.smul_def, ← hear_const, ← map_mul]
  rfl

/-- Linear induction for any fixed finite symbol readout. -/
lemma tune_rec {β : Type} [Finite β] (f : α → β) (P : u.R.A → Prop)
    (zero : P 0)
    (add : ∀ ⦃x y⦄, P x → P y → P (x+y))
    (smul : ∀ ⦃x⦄, P x → ∀ c : K, P (c • x))
    (binary : ∀ g : β → 𝓞 K, (∀ b, g b = 0 ∨ g b = 1) → P (u.hear (g ∘ f)))
    (x : β → K) : P (u.tune (x ∘ f)) := by
  classical
  let := Fintype.ofFinite β
  let d (b i : β) : 𝓞 K := if b = i then 1 else 0
  have e : x ∘ f = ∑ b, x b • (fun a => (d b (f a) : K)) := by ext; simp [d]
  rw [e,map_sum]
  exact Finset.sum_induction _ P add zero fun b _ => by
    rw [map_smul]
    exact smul (binary (d b) (fun i => by unfold d; split <;> simp)) _

/-! ## Comparison with integer spectral tests -/

abbrev Coord (K : Type) [Field K] [NumberField K] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 K)

section
omit [IsGalois ℚ K]

def coeff (i : Coord K) := (RingOfIntegers.basis K).coord i

lemma coeff_ext {x y : 𝓞 K} (h : ∀ i, coeff i x = coeff i y) : x = y :=
  (RingOfIntegers.basis K).repr.injective (Finsupp.ext h)

end

variable (F : Frame S) (U : Set F.M)

def recd (x : α → 𝓞 K) : u.B :=
  u.w.M.oe F U (u.w.signal x)

def coord (i : Coord K) : u.B →ₗ[u.A] u.A := Over.coord (RingOfIntegers.basis K) i

lemma coord_oe (x : u.B) (i : Coord K) :
    u.coord i (u.w.M.oe F U x) = u.w.M.wact.e F U (u.coord i x) :=
  u.w.M.coord_oe ..

lemma coord_recd (x : α → 𝓞 K) (i : Coord K) :
    u.coord i (u.recd F U x) = u.w.proj F U (fun a => coeff i (x a)) := by
  rw [recd,coord_oe,coord,World.coord_signal]
  rfl

lemma ehear_zero (x : α → 𝓞 K) :
    u.R.p.e F U (u.hear x) = 0 ↔
      ∀ i, u.w.proj F U (fun a => coeff i (x a)) = 0 := by
  simp only [← coord_recd,e_hear, map_eq_zero_iff _ u.embed_inj, recd]
  exact ⟨fun h i => h ▸ map_zero _, fun h =>
    Over.ext _ fun i => (h i).trans (map_zero _).symm⟩

lemma ehear_int (x : α → ℤ)
    (h : u.w.proj F U (fun a => x a) = 0) :
    u.R.p.e F U (u.hear (fun a => x a)) = 0 := by
  rw [ehear_zero]
  intro i
  have e (n : ℤ) : coeff i (n : 𝓞 K) = coeff i 1 * n := by
    simpa [mul_comm n] using map_zsmul (coeff i) n 1
  simp only [e,Int.cast_mul]
  change u.w.proj F U ((coeff i 1 : Ainf p) • (fun a => (x a : Ainf p))) = _
  rw [map_smul, h, smul_zero]

lemma hear_pos (x : α → 𝓞 K) : u.R.Pos (u.hear x) := by
  intro d hd hd'
  have c : -d < 0 := by simpa using hd
  have e : u.R.below (-d) (u.hear x) = 0 := by
    unfold Stage.below Normal.cut
    erw [ehear_zero]
    intro i
    exact u.pos _ _ (isCell_half _ c.ne) ⟨-d,c,fun q hq => by
      rw [← Frame.inner_H]
      exact hq⟩ _
  have g := u.R.split c.ne (u.hear x)
  rw [e,zero_add,Stage.above,neg_neg] at g
  exact ⟨hd',g⟩

lemma tune_pos (x : α → K) : u.R.Pos (u.tune x) :=
  u.tune_rec id u.R.Pos u.R.Pos.zero (fun _ _ => Stage.Port.ok.add)
    Stage.ge_scalar (fun _ _ => u.hear_pos _) x

end Radio

end OAI.NumberTheory.RankCircuits.Sharp
