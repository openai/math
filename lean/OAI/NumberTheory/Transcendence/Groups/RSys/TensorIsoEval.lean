module

public import OAI.NumberTheory.Transcendence.Groups.RSys.TensorIso
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants

/-!
# Tensor isomorphisms are determined by their action on a generator

Compatibility with sums and duals follows automatically.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {D F : Type} [Field D] [Algebra D ℂ] [Field F] [Algebra F ℂ]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace Coordinates

variable (c : Coordinates K I F) (R : Type*) [CommRing R] [Algebra F R]
variable (X : RSys K I n) (Y : RSys K I m)

lemma read_matInl : c.read R X (X.sum Y) (matInl n m ℂ) = matInl n m R := by
  rw [read, dummy_sum, dR_matInl, ← map_matInl (algebraMap F ℂ), matOver_map, map_matInl]

lemma read_matInr : c.read R Y (X.sum Y) (matInr n m ℂ) = matInr n m R := by
  rw [read, dummy_sum, dR_matInr, ← map_matInr (algebraMap F ℂ), matOver_map, map_matInr]

lemma read_matEv : c.read R (X.tens X.dual) (unit K I) (matEv n ℂ) = matEv n R := by
  rw [read, dummy_tens, dummy_dual, dummy_unit, dR_matEv, ← map_matEv (algebraMap F ℂ),
    matOver_map, map_matEv]

end Coordinates

namespace Pred.TensorIso

variable {p : Pred K I} {d : Coordinates K I D} {c : Coordinates K I F}
variable {R : Type*} [CommRing R] [Algebra D R] [Algebra F R]
variable (g : p.TensorIso d c R) (hp : p.TensorClosed)
variable {X : RSys K I n} {Y : RSys K I m}

lemma atObj_sum (hx : p X) (hy : p Y) (h : p (X.sum Y)) :
    g.atObj (X.sum Y) h = glSum (g.atObj X hx, g.atObj Y hy) := by
  apply Units.ext
  apply mat_cols_ext
  · have e := g.natural (X.isHom_matInl Y) hx h
    rw [c.read_matInl, d.read_matInl] at e
    exact e.symm.trans (msq_matInl ..)
  · have e := g.natural (X.isHom_matInr Y) hy h
    rw [c.read_matInr, d.read_matInr] at e
    exact e.symm.trans (msq_matInr ..)

lemma atObj_dual (hx : p X) :
    g.atObj X.dual (hp.dual hx) = glDual (g.atObj X hx) := by
  have e := g.natural X.isHom_matEv (hp.tens hx (hp.dual hx)) hp.unit
  rwa [c.read_matEv, d.read_matEv, g.unit, g.tens X X.dual hx (hp.dual hx),
    Units.val_one, Matrix.one_mul, matEv_mul_iff] at e

lemma atObj_eval (hx : p X) (e : TensorExpr) :
    g.atObj (X.eval e) (hp.eval hx e) = e.eval (g.atObj X hx) := by
  induction e with
  | x => rfl
  | one => exact g.unit hp.unit
  | plus a b ih jh =>
    have h := g.atObj_sum (hp.eval hx a) (hp.eval hx b) (hp.eval hx (a.plus b))
    rw [ih, jh] at h
    exact h
  | tens a b ih jh =>
    have h := g.tens _ _ (hp.eval hx a) (hp.eval hx b) (hp.eval hx (a.tens b))
    rw [ih, jh] at h
    exact h
  | dual a ih =>
    have h := g.atObj_dual hp (hp.eval hx a)
    rw [ih] at h
    exact h

variable (g' : p.TensorIso d c R) {f : Matrix m n ℂ}

lemma agree_mono {hx : p X} {hy : p Y}
    (hf : X.IsHom Y f) (hi : Function.Injective f.mulVec)
    (h : g.atObj Y hy = g'.atObj Y hy) :
    g.atObj X hx = g'.atObj X hx := by
  apply Units.ext
  apply mat_cancel_left (c.read_minj R hf hi)
  rw [g.natural hf hx hy, g'.natural hf hx hy, h]

lemma agree_epi {hx : p X} {hy : p Y}
    (hf : X.IsHom Y f) (hs : Function.Surjective f.mulVec)
    (h : g.atObj X hx = g'.atObj X hx) :
    g.atObj Y hy = g'.atObj Y hy := by
  apply Units.ext
  apply mat_cancel_right (d.read_msurj R hf hs)
  rw [← g.natural hf hx hy, ← g'.natural hf hx hy, h]

include hp in
lemma agree_generatedBy {hx : p X} {hy : p Y}
    (hg : Y.GeneratedBy X) (h : g.atObj X hx = g'.atObj X hx) :
    g.atObj Y hy = g'.atObj Y hy := by
  obtain ⟨e,u,Z,i,q,hi,hi',hq,hq'⟩ := hg
  have hz : p Z := hp.subquotient (hp.eval hx e) (.of_mono hi hi')
  apply g.agree_epi g' (hx := hz) hq hq'
  apply g.agree_mono g' (hy := hp.eval hx e) hi hi'
  rw [g.atObj_eval hp hx, g'.atObj_eval hp hx, h]

/-- Evaluation on the generator. -/
def evalGenerator (g : X.Principal.TensorIso d c R) : GL n R := g.atObj X X.principal_self

lemma injective_evalGenerator (X : RSys K I n) :
    Function.Injective (evalGenerator (X := X) (d := d) (c := c) (R := R)) :=
  fun _ _ h => ext fun _ hy => agree_generatedBy _ X.tensorClosed_principal _
    (hx := X.principal_self) hy h

end Pred.TensorIso
end OAI.NumberTheory.Transcendence.Groups.RSys
