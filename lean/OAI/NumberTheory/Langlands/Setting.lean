module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Baton
public import OAI.NumberTheory.Langlands.Duct

/-!
# D platform incidence identities

Here `Trim` and `Plants` are asked for as needed (they come
via Production on the stations in use).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
open DG

variable {I : Type} {M : Machine I} (k : Hedge M) {g : Guard M}
variable (i : g.Narrower k.guard k.st.U)

lemma wchain {f : Guard M}
    (a : f.Narrower g k.st.U) (b : f.Narrower k.guard k.st.U) (K : Graph) :
    ((widen (H := k.withGuard g) a).box (.id K)).comp
      ((widen (H := k) i).box (.id K)) =
      (widen (H := k) b).box (.id K) :=
  Graph.Map.box_comp ..

lemma wsquare {R : M.Revision} (l : Hedge (M.revise R)) {f : Guard (M.revise R)}
    (j : f.Narrower l.guard l.st.U)
    (a : (k.withGuard g).Includes (l.withGuard f)) (b : k.Includes l) :
    a.graph.comp (widen (H := l) j) = (widen (H := k) i).comp b.graph :=
  rfl

lemma wsquare_reprise {J : Type} {π : J → I} (l : Hedge (M.retake π))
    {f : Guard (M.retake π)} (j : f.Narrower l.guard l.st.U)
    (a : (k.withGuard g).Reprise π (l.withGuard f)) (b : k.Reprise π l) :
    a.graph.comp (widen (H := l) j) = (widen (H := k) i).comp b.graph :=
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}


namespace Rise.RawD

variable {r' r'' : x.Forms t}
variable {rd : x.RawD s r} {rd' : x.RawD s r'} {rd'' : x.RawD s r''}
variable {H K L : I → ℝ}
variable {u : x.Reads}

variable [SealLaw]

abbrev Cactus (rd : x.RawD s r) (v : t.Valid) (U : UFrame I) (f : Face) (H : I → ℝ)
    (u : x.Reads) :=
  ∀ d, (rd.hedge v U f H).grove.Plants ((gens (rd.station v U f H u)).row d)

lemma climb_comp
    (a : (rd.climbPtr rd' v U f H u).Ray)
    (b : (rd'.climbPtr rd'' v U f H u).Ray)
    (src : Trim (rd.station v U f H u))
    (tgt : Trim (rd''.station v U f H u))
    (plants : rd''.Cactus v U f H u) :
    rd.climb rd' v U f H u ≫ rd'.climb rd'' v U f H u =
      rd.climb rd'' v U f H u := by
  have ia : rd.climbs rd' v U f H := a.ok
  have ib : rd'.climbs rd'' v U f H := b.ok
  exact a.chain_pre b src tgt (rd.climbPtr ..) (ia.trans ib)
    ((ia.bywater ib).box_comp plants)

lemma drain_comp
    (a : (rd.drainPtr v U f H K u).Ray)
    (b : (rd.drainPtr v U f K L u).Ray)
    (src : Trim (rd.station v U f H u))
    (tgt : Trim (rd.station v U f L u)) :
    rd.drain v U f H K u ≫ rd.drain v U f K L u =
      rd.drain v U f H L u := by
  have i : (rd.guard v H).Narrower (rd.guard v K) U := a.ok
  have j : (rd.guard v K).Narrower (rd.guard v L) U := b.ok
  have k : (rd.guard v H).Narrower (rd.guard v L) U :=
    ⟨(i.accepts.and j.accepts).mono fun _ h _ _ _ _ e => h.2 _ (h.1 _ e)⟩
  refine a.chain b src tgt (rd.drainPtr ..) k ?_
  exact (rd.hedge v U f L).wchain (g := rd.guard v K) (f := rd.guard v H) j i k _

lemma drain_id (h : Trim (rd.station v U f H u)) :
    rd.drain v U f H H u = 𝟙 _ := by
  have k := rd.sheds v U (H := H) (K := H) fun _ => le_rfl
  refine (rd.drainPtr ..).ray_id h k ?_
  exact Graph.Map.box_id

lemma climb_drain
    (a : (rd.climbPtr rd' v U f H u).Ray)
    (b : (rd'.drainPtr v U f H K u).Ray)
    (c : (rd.drainPtr v U f H K u).Ray)
    (d : (rd.climbPtr rd' v U f K u).Ray)
    (src : Trim (rd.station v U f H u))
    (tgt : Trim (rd'.station v U f K u)) :
    rd.climb rd' v U f H u ≫ rd'.drain v U f H K u =
      rd.drain v U f H K u ≫ rd.climb rd' v U f K u := by
  refine a.square b c d src tgt ?_
  exact Graph.Map.box_strip <|
    (rd.hedge v U f K).wsquare
      (g := rd.guard v H) (R := (x.engine s r').R) (f := rd'.guard v H)
      c.ok (rd'.hedge v U f K) b.ok a.ok d.ok

lemma retrace_drain {J : Type} {V : UFrame J} {π : V.Reindex U}
    {w : (x.pre π).Reads}
    (a : (rd.retracePtr v f H π u w).Ray)
    (b : ((rd.row π).drainPtr v V f (H ∘ π) (K ∘ π) w).Ray)
    (c : (rd.drainPtr v U f H K u).Ray)
    (d : (rd.retracePtr v f K π u w).Ray)
    (src : Trim (rd.station v U f H u))
    (tgt : Trim ((rd.row π).station v V f (K ∘ π) w)) :
    rd.retrace v f H π u w ≫ (rd.row π).drain v V f (H ∘ π) (K ∘ π) w =
      rd.drain v U f H K u ≫ rd.retrace v f K π u w := by
  refine a.square b c d src tgt ?_
  exact Graph.Map.box_strip <|
    (rd.hedge v U f K).wsquare_reprise
      (π := π) (g := rd.guard v H) (f := (rd.row π).guard v (H ∘ π))
      c.ok ((rd.row π).hedge v V f (K ∘ π)) b.ok
      (rd.reprise v f H π) (rd.reprise v f K π)

end Rise.RawD
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
