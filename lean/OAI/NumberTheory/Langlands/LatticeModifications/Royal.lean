module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Spec
public import OAI.NumberTheory.Langlands.LatticeModifications.Draw
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget

/-!
# The door fee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab XP

theorem royal_vec {σ : Type} [Finite σ] (y : σ → ℝ) :
    (railPath σ).vec y = duo y 0 := by
  have e : railPath σ = Route.ofReal (only ℝ) := by
    apply Route.ext_qr
    · simp [railPath]
    intro x
    simp [railPath]
  rw [e]
  rfl

namespace Regalia

open Euler

variable {ι σ τ : Type} [Finite σ] [Finite τ]
  (p : Regalia ι) (u : ι → σ → ℝ) (q : Route σ τ)

open Classical in
def code (maker : Prop) (r : ℚ) : MvPolynomial (Option σ) ℂ :=
  if maker then p.patch (fun i => duo (u i) 0) (duo 0 (-1))
  else r • p.form (fun i => duo (u i) 0)

def spec (maker : Prop) (r : ℚ) : BP.Spec (Option σ) :=
  ⟨maker, Venue.symbol (p.code u maker r)⟩

lemma pushDir_op (d : σ → ℝ) :
    pushDir q.lin (op d) = op (q.vec d) := by
  change pushDir q.lin (dir (rc d)) = _
  rw [pushDir_dir,q.real]
  rfl

lemma pushDir_form :
    pushDir q.lin (p.form u) = p.form (q.vec ∘ u) := by
  rw [form, ← AlgHom.coe_toRingHom, p.map_normal, form]
  simp [Function.comp_def,pushDir_op]


lemma pushDir_patch (d : σ → ℝ) :
    pushDir q.lin (p.patch u d) = p.patch (q.vec ∘ u) (q.vec d) := by
  rw [patch, map_sub,pushDir_form,← AlgHom.coe_toRingHom,p.map_normal,patch]
  simp [Function.comp_def,pushDir_op]

omit [Finite σ] in
lemma symbol_eq_writer (a : MvPolynomial σ ℂ) : Venue.symbol a = writer a := by
  refine LinearMap.ext fun _ => ?_
  rw [writer_apply]
  rfl

lemma trace_writer (r : ℚ) :
    (p.spec u False r).writer = Venue.promote (railPath σ) ((r : ℂ) • p.width u) := by
  have s : (r : ℂ) • p.width u = Venue.symbol (r • p.form u) := by
    rw [symbol_eq_writer]
    refine LinearMap.ext fun _ => ?_
    rw [LinearMap.smul_apply, width, writer_apply, writer_apply,
      ← Rat.cast_smul_eq_qsmul ℂ r, map_smul, LinearMap.smul_apply, eval_smul]
  rw [s, Venue.promote_symbol (by simp [railPath]),map_rat_smul, pushDir_form]
  simp only [Function.comp_def, royal_vec, spec, code, ↓reduceIte]

end Regalia

namespace BP

variable {ι σ : Type} [Finite σ] {p : Regalia ι} {u : ι → σ → ℝ} {r : ℚ}
  {L : Lab σ} {M : Lab (Option σ)} {A : Scene L} {m : Seal.Mode}
  {X : Gadget A M} {k : ℝ} {wage}

lemma Score.maker
    (s : Score m (railPath σ) X (p.spec u True r) k wage) :
    Credit m (railPath σ) X
      (some (p.correction (fun i => duo (u i) 0) (duo 0 (-1)))) k wage := by
  unfold Regalia.correction
  simpa only [Regalia.spec, Regalia.code, ↓reduceIte, Regalia.symbol_eq_writer]
    using s.exact True.intro

lemma Score.trace [SealLaw] [BookLaw]
    (s : Score m (railPath σ) X (p.spec u False r) k wage)
    (ar : A.Ready) (a : (A.sec m).Staffed) (v : X.V.License L (railPath σ)) :
    ∃ k', Credit m (railPath σ) X none k'
      (fun z => wage z - r * p.width u ((A.sec m).P.χ z)) :=
  s.credit ar a v _ (p.trace_writer u r)

end BP

end OAI.NumberTheory.Langlands.LatticeModifications
