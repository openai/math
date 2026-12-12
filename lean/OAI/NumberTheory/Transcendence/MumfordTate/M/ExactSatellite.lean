module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactPull
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactNative

/-!
# The satellite via the native dual

Compatibility of duality on periods, connections and monodromy.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH
open Groups

variable {B : L.Base} {n : Type}

def dualConn (N : Potential B n) : Potential B n := fun r => -(N r)ᵀ

lemma conn_dual (q : ℚ[X]) (N : Matrix n n ℚ[X]) (z) :
    conn q (-Nᵀ) z = -(conn q N z)ᵀ := by
  rw [conn, Matrix.map_neg _ (map_neg _), conn, transpose_smul, transpose_map, smul_neg]

lemma dualConn_finite (N : Matrix n n ℚ[X]) :
    dualConn (finiteConn B N) = finiteConn B (-Nᵀ) :=
  funext fun _ => (conn_dual ..).symm

lemma dualConn_reciprocal (q : ℚ[X]) (N : Matrix n n ℚ[X]) :
    dualConn (reciprocal B q N) = reciprocal B q (-Nᵀ) := by
  funext r
  rw [dualConn, reciprocal, reciprocal, conn_dual, transpose_smul, smul_neg]

namespace Journey

variable [DecidableEq n] [Fintype n] {J : Journey B n}
    {N : Potential B n}

/-- Dual with GL-data `m` for the original monodromy supplied. -/
def dual (J : Journey B n) (m : B.Loop → GL n ℤ) : Journey B n where
  mon p := (glDual (m p)).val
  P r := glDual (J.P r)

lemma Travels.dual (h : J.Travels) (m) (hm : ∀ p, J.mon p = (m p).val) :
    (J.dual m).Travels := by
  intro p r
  have e : J.P (pre p r) =
      J.P r * GeneralLinearGroup.map (algebraMap ℤ ℂ) (m p) := by
    apply Units.ext
    rw [h, hm]
    rfl
  dsimp only [Journey.dual]
  rw [e, map_mul, ← map_glDual]
  rfl

lemma Runs.dual (h : J.Runs N) (m) : (J.dual m).Runs (dualConn N) :=
  h.inv.transpose.replace (fun _ => rfl) (fun r => by
    rw [transpose_mul, dualConn, Matrix.neg_mul, neg_neg]
    rfl)

lemma Runs.regular_dual (h : J.Runs N) (hr : Regular N) :
    Regular (dualConn N) := by
  obtain ⟨q,hq,M,T,ht⟩ := hr
  refine ⟨q,hq,-Mᵀ,glDual T,?_⟩
  rw [← dualConn_reciprocal]
  refine Strand.Connects.horizontal (f := ⟨1,_⟩) ?_
    (h.dual (fun _ => 1)) ((h.gauge ht).dual (fun _ => 1))
  intro r
  dsimp only [Journey.dual, Journey.gauge]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, map_mul, ← map_glDual]
  rfl

end Journey

namespace Fort

def star (D : Fort B) := D.native.dual D.S.P.mon

lemma satellite_eq (D : Fort B) : D.satellite = D.h.pull D.star := rfl

/-- The satellite connection (`Fort.connection` in Origin). -/
def pulledDual (D : Fort B) :=
  D.h.transform (dualConn (finiteConn _ D.matrix))

variable [Native] {D : Fort B}

lemma Ok.star_travels (h : D.Ok) : D.star.Travels :=
  (Native.facts h).travels.dual _ fun _ => rfl

lemma Ok.star_runs (h : D.Ok) : D.star.Runs (finiteConn _ (-D.matrixᵀ)) := by
  rw [← dualConn_finite]
  exact (Native.facts h).runs.dual _

lemma Ok.travels (h : D.Ok) : D.satellite.Travels :=
  D.h.travels h.star_travels

lemma Ok.runs (h : D.Ok) : D.satellite.Runs D.pulledDual :=
  D.h.runs ((Native.facts h).runs.dual _)

lemma Ok.regular (h : D.Ok) : Regular D.pulledDual :=
  D.h.regular ((Native.facts h).runs.regular_dual (Native.facts h).regular)

end Fort
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
