module

public import OAI.NumberTheory.Langlands.WD.Defs
public import OAI.NumberTheory.Langlands.FRep.OpenKer.IndOpenKer

/-!
# Induction of Weil–Deligne pairs

The Weil representation is coinduced. In function coordinates the monodromy operator
acts pointwise, with the norm scaling forced by equivariance.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W W' : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (D : WD k W) (f : W →* W') [f.range.FiniteIndex]

/-- Monodromy on the induced pair. -/
@[no_expose] def indN (hf : Compatible f) : Module.End k (D.r.ind f) where
  toFun x := FRep.indMk
    (fun g => normChar W' k g • D.N (D.r.indEval f g x))
    (by
      intro a g
      rw [map_mul, FRep.indEval_mul, map_smul, relation, smul_smul,
        normChar_apply, hf.q_zpow_deg, mul_comm])
  map_add' x y := by
    apply FRep.ind_ext
    intro g
    simp only [map_add, FRep.indEval_mk, smul_add]
  map_smul' c x := by
    apply FRep.ind_ext
    intro g
    simp only [RingHom.id_apply, map_smul, FRep.indEval_mk]
    exact smul_comm _ _ _

variable (hf : Compatible f) (ho : IsOpenMap f)

theorem indEval_indN (g : W') (x : D.r.ind f) :
    D.r.indEval f g (D.indN f hf x) = normChar W' k g • D.N (D.r.indEval f g x) := by
  simp [indN]

theorem indEval_indN_pow (g : W') (n : ℕ) (x : D.r.ind f) :
    D.r.indEval f g ((D.indN f hf ^ n) x) =
      normChar W' k g ^ n • (D.N ^ n) (D.r.indEval f g x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      indEval_indN, ih, map_smul, smul_smul]

/-- Induced Weil–Deligne pair. -/
@[instance_reducible]
def ind (hf : Compatible f) (ho : IsOpenMap f) : WD k W' where
  r := D.r.ind f
  N := D.indN f hf
  nilpotent := by
    obtain ⟨n, hn⟩ := D.nilpotent
    use n
    apply LinearMap.ext
    intro x
    apply FRep.ind_ext
    intro g
    rw [indEval_indN_pow, hn]
    simp
  relation a x := by
    apply FRep.ind_ext
    intro g
    rw [FRep.indEval_ρ, indEval_indN, map_smul, indEval_indN, FRep.indEval_ρ,
      map_mul, smul_smul, mul_comm]
    rfl
  openKer := D.openKer.ind f ho

theorem r_ind : (D.ind f hf ho).r = D.r.ind f := rfl

theorem indEval_N_ind (g : W') (x : D.r.ind f) :
    D.r.indEval f g ((D.ind f hf ho).N x) =
      (q W' : k) ^ deg g • D.N (D.r.indEval f g x) :=
  D.indEval_indN f hf g x

end OAI.NumberTheory.Langlands.WD
