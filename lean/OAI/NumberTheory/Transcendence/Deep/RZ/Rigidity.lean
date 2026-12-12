module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Elementary
public import OAI.NumberTheory.Transcendence.Geo.Topos.FromSections

/-!
# Rigidity for valuation spaces: statement

If `V` is a valuation ring of an algebraically closed field `k` of
characteristic zero and `K` is any algebraically closed extension,
let `X` be the Riemann–Zariski space of `K/V`. Then

  `V/n → RΓ(X, O/n)`

is a quasi-isomorphism, for every positive integer `n`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

variable {k K : Type} [Field k] [Field K]

/-- The canonical map from the constant source `V/n` in degree zero. -/
def baseMap (f : k →+* K) (V : ValuationSubring k) (n : ℕ) :
    Cx.single 0 (V ⧸ Ideal.span {(n : V)}) ⟶ₖ
      ((((sheaf (inclBase f V)).mod n).toAbSh).single 0).Rsections :=
  AbSh.fromSections _ 0 (baseMod f V n).toAddMonoidHom

def Rigidity : Prop :=
  ∀ {k K : Type} [Field k] [Field K] [CharZero k] [IsAlgClosed k] [IsAlgClosed K]
    (f : k →+* K) (V : ValuationSubring k) (n : ℕ), n ≠ 0 →
      (baseMap f V n).Qiso

theorem qiso_baseMap_iff (f : k →+* K) (V : ValuationSubring k) (n : ℕ) :
    (baseMap f V n).Qiso ↔
      ((sheaf (inclBase f V)).mod n).toAbSh.Acyclic ∧ Function.Bijective (baseMod f V n) :=
  AbSh.qiso_fromSections_iff ((sheaf (inclBase f V)).mod n).toAbSh (baseMod f V n).toAddMonoidHom

theorem Constant.assemblyStep : Rigidity → Constant := by
  intro R k K _ _ _ _ _ f V n hn
  exact ((qiso_baseMap_iff f V n).mp (R f V n hn)).2

/-- Characterize the base map using stalks. -/
theorem baseMap_eq (f : k →+* K) (V : ValuationSubring k) (n : ℕ)
    (g : Cx.single 0 (V ⧸ Ideal.span {(n : V)}) ⟶ₖ
      (((sheaf (inclBase f V)).mod n).toAbSh.single 0).globalCx)
    (h : ∀ x (a : V),
      (CxSh.sectionEval _ _ x ()).f 0 (g.f 0 (Cx.single.mk 0 (Ideal.Quotient.mk _ a))) =
        Cx.single.mk 0 ((sheaf _).mkMod n x (base f V a x ()))) :
    baseMap f V n = (CxSh.intoRsections _).comp g := by
  refine AbSh.fromSections_eq 0 _ _ fun x q => ?_
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact h x a

end OAI.NumberTheory.Transcendence.RZ
