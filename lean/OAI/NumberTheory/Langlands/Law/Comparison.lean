module

public import OAI.NumberTheory.Langlands.Law.Descends
public import OAI.NumberTheory.Langlands.Law.Amp

/-!
# Stable isomorphism and comparison

The comparison assertion will be used to derive attainment, unification,
and joining.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Law

variable [Serre.Available.{0}] {C A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
  [TensorMeasured A] {I : Type} {U : UFrame I}

def StableIso (F G : AF C A) : Prop :=
  ∃ (I : Type) (U : UFrame I), BatteryIso (F.seq (U.rankedDiag A)) (G.seq (U.rankedDiag A))

class ComparisonAPI : Prop where
  compare {C A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
    [QLinear A] [AllLengths A]
    (hs : HasSeed A) {F G : AF C A} (h : own F = own G) : StableIso F G

section
variable {F G : AF C (Step U A)} {L : TLaw C A}

theorem Descends.iso (h : Descends L F) (e : AI F G) : Descends L G :=
  h.of_own (observe_iso e.symm (.refl _))

theorem Descends.amp {W} (h : Descends L F) (w : len _ W = 1) :
    Descends L (Law.amp F W) :=
  h.of_own (observe_battery _ _ w)

theorem descends_diag (U : UFrame I) (F : AF C A) :
    Descends (own F) (F.seq (U.rankedDiag A)) :=
  fun p x => (Raw.const U (p.map F)).rk_pair x

end

variable {F G H : AF C A}

theorem BatteryIso.reindex {J : Type} {V : UFrame J}
    (h : BatteryIso (F.seq (U.rankedDiag A)) (G.seq (U.rankedDiag A)))
    (r : V.Reindex U) :
    BatteryIso (F.seq (V.rankedDiag A)) (G.seq (V.rankedDiag A)) := by
  rw [← r.rankedDiag_seq A]
  exact h.post (r.rankedT _) (r.ranked_scales _)

theorem BatteryIso.stable (h : BatteryIso F G) : StableIso F G :=
  let v := UFrame.omega
  ⟨_,v,h.post (v.rankedDiagT _) (v.rankedDiag_scales _)⟩

theorem StableIso.symm (h : StableIso F G) : StableIso G F :=
  let ⟨_,_,h⟩ := h
  ⟨_,_,h.symm⟩

theorem StableIso.trans (h : StableIso F G) (k : StableIso G H) : StableIso F H :=
  let ⟨_,u,h⟩ := h
  let ⟨_,v,k⟩ := k
  ⟨_,u.prod v,(h.reindex (u.prodFst v)).trans (k.reindex (u.prodSnd v))⟩

theorem StableIso.own_eq (h : StableIso F G) : own F = own G := by
  obtain ⟨_,u,h⟩ := h
  have r (P : AF C A) := observe_post P (AF.id A) (j := u.rankedDiagT A) (u.rankedDiag_scales A)
  exact (r F).symm.trans ((h.observe_eq _).trans (r G))

end OAI.NumberTheory.Langlands.Law

