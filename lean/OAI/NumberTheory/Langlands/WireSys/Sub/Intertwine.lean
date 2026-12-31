module

public import OAI.NumberTheory.Langlands.WireSys.Describes

/-!
# Intertwining and inclusions

Lifts of commuting embeddings intertwine up to based comparison.
Inclusions also commute with realizations.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.Sub

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {U V : R.wires.Sub}
  {c c' : Bool}

section
variable {H : U.sys.ArithModel} {K : V.sys.ArithModel}

theorem Describes.intertwine [BasedUniqueAPI]
    (v : U.Describes c H) {T : WireSys R.N} {N : T.ArithModel}
    {a : U.sys.Emb U.sys} {b : T.Emb T} {f : U.sys.Emb T}
    {s : BasedTMap H.F H.F} {t : BasedTMap N.F N.F} {i : BasedTMap H.F N.F}
    (hs : H.ScaledLift H a s) (ht : N.ScaledLift N b t)
    (hi : H.ScaledLift N f i)
    (e : ∀ ⦃X⦄ (p : U.sys.pred X), f (a p) = b (f p)) :
    Nonempty ((s.seq i).Iso (i.seq t)) := by
  have eq : f.comp a = b.comp f := Emb.ext fun p => e p
  exact v.iso (hs.seq hi) (eq.symm ▸ hi.seq ht)

/-- A lift of an inclusion. -/
abbrev LiftIncl (H : U.sys.ArithModel) (K : V.sys.ArithModel)
    (h : U ≤ V) (m : BasedMap H.F K.F) : Prop :=
  H.Lifts K (inclusion h) m.toBasedTMap

theorem liftIncl [BasedLiftAPI c] (v : U.Describes c H) (w : V.Describes c' K)
    (h : U ≤ V) (hc : c ≤ c') :
    ∃ m, LiftIncl H K h m :=
  v.full.exists_lift_map v.generates _
    (fun ht => w.complete (show c' = ⊤ from top_unique (show true ≤ c' from ht ▸ hc)))
    _ (fun _ p _ => (w.d_eq _).trans (v.d_eq p).symm)

end

theorem realize_liftIncl [BasedUniqueAPI]
    {H : U.arithModel.Resolution} {K : V.arithModel.Resolution}
    (v : H.Valid c) (w : K.Valid c')
    {h : U ≤ V} {m : BasedMap H.F K.F}
    (hm : LiftIncl H.toArithModel K.toArithModel h m) :
    Nonempty (((m.seq K.realize).toBasedTMap).Iso H.realize.toBasedTMap) := by
  refine v.iso (hm.scaled.seq w.scaledLift_realize) ?_
  exact ArithModel.Lifts.scaled (N := V.arithModel) (i := H.realize) (fun _ p => v.realize_cut p)

end OAI.NumberTheory.Langlands.WireSys.Sub
