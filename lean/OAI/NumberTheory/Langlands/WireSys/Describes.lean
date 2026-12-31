module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.LiftsCoherence
public import OAI.NumberTheory.Langlands.ResolutionLift

/-!
# Models without realization

For the horizontal categories over a system of cuts, we can characterize
the models even without a realization over the ambient arithmetic.
This is used in particular for completing even when the ambient arithmetic
is not itself form-complete.
-/

namespace OAI.NumberTheory.Langlands.WireSys

public section
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]

/-- Describes the horizontal categories on this system of cuts,
with the given completion setting. -/
structure Sub.Describes (U : R.wires.Sub) (c : Bool) (H : U.sys.ArithModel) : Prop where
  full : H.Full
  generates : H.F.FormGenerates c
  complete : c = true → H.R.FormComplete
  d_eq {X} (p : U.sys.pred X) : H.d p = U.arithModel.d p

variable {U : R.wires.Sub} {c : Bool}

theorem ArithModel.Resolution.Valid.describes
    {H : U.arithModel.Resolution} (v : H.Valid c) :
    U.Describes c H.toArithModel :=
  ⟨v.full, v.generates, v.complete, fun p => v.d_eq p⟩

namespace Sub.Describes

variable {H : U.sys.ArithModel} {T : WireSys R.N} {N : T.ArithModel}

/-- Obtain realization into any complete model data. -/
theorem resolution [BasedLiftAPI c] [BasedTestAPI]
    (v : U.Describes c H)
    (K : U.sys.ArithModel)
    (hc : c = true → K.R.FormComplete)
    (e : ∀ ⦃X⦄ (p : U.sys.pred X), K.d p = U.arithModel.d p) :
    ∃ m, ArithModel.Resolution.Valid (M := K) ⟨H, m⟩ c := by
  have he {X} (p : U.sys.pred X) : K.d p = H.d p := (e p).trans (v.d_eq p).symm
  obtain ⟨m,hm⟩ := v.full.exists_lift_map v.generates K hc (.id _) (fun _ p _ => he p)
  refine ⟨m, v.full, v.generates, v.complete, (fun p => hm p),
    BasedTestAPI.cutExact m v.generates ?_⟩
  intro X q
  obtain ⟨p,rfl⟩ := v.full q
  rw [hm]
  exact he p

/-- Two scaled lifts of the same embedding are based isomorphic. -/
theorem iso [BasedUniqueAPI] (v : U.Describes c H)
    {i j : BasedTMap H.F N.F} {f : U.sys.Emb T}
    (hi : H.ScaledLift N f i) (hj : H.ScaledLift N f j) :
    Nonempty (i.Iso j) := by
  refine (i.nonempty_iso_iff j v.generates (fun _ => hi.continuousForms)
    (fun _ => hj.continuousForms)).mpr ?_
  intro X p
  obtain ⟨q,rfl⟩ := v.full p
  exact (hi.1 q).trans (hj.1 q).symm

end Sub.Describes
end
end OAI.NumberTheory.Langlands.WireSys
