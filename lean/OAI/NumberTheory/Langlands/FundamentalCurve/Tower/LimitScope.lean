module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SubSecant
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SecantUniform

/-!
# Simultaneous limits after completion over directed levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J K : Type} [Finite J] {X : B.R.N}

abbrev sublevel (L : T.Level) : T.unary.Sub :=
  T.D.sub.incl.comap L.D.sub

/-- The sublevel secants theorem (including rank completion). -/
structure LimitScope (T : Tower B) : Prop extends T.SecantLaws where
  stable (L : T.Level) : T.D.action.Stable (sublevel L)
  attained (L : T.Level) : (sublevel L).sys.Attained
  sub (L : T.Level) (J : Type) [Finite J] :
    subpower (sublevel L) J = T.stages (fun _ => L)
  directed {ι : Type} [Nonempty ι] (L : ι → T.Level) (h : Directed (· ≤ ·) L) :
    let V := (⨆ i, sublevel (L i)).metricClosure
    T.D.action.Stable V ∧ V.sys.Attained ∧
      ∀ (J : Type) [Finite J],
      subpower V J = (⨆ i, T.stages (fun _ => L i)).metricClosure
  subsecant {I J : Type} [Finite J]
    {V : T.unary.Sub} [V.sys.Attained] (hv : T.D.action.Stable V)
    {U : UFrame I} {z : I → J → T.Z} (h : T.Escapes z U.f)
    {S : WireSys B.R.N} (Q : UL U (fun _ => V.sys) S) :
    ∃! e : (subpower V J).sys.Emb S,
      ∀ (j : J) {X} (p : V.sys.pred X),
        e (subaxis V j p) = Q.cls fun i => (T.D.action.restrict hv).act (z i j) p
  exists_ul {I : Type} (U : UFrame I) (S : WireSys B.R.N) :
    ∃ R, Nonempty (UL U (fun _ => S) R)
  uniform {I J K : Type} [Finite J] {l : Filter I} {z : I → J → T.Z} (h : T.Escapes z l)
    {A : K → B.R.N} {X : B.R.N} {s : Set (∀ k, T.unary.pred (A k))}
    (t : Probe A X) (j : K → J)
    (hs : TotallyBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ s,
      |rk (t.eval T.unary (fun k => T.D.action.act (z i (j k)) (p k))) -
        rk (t.eval (T.prod J) (fun k => T.axis (j k) (p k)))| < ε

omit [B.R.NeutralTensor] in
/-- Thus compatible placements for a directed collection are the same
as placements coming from the top group (time coordinate unaffected). -/
theorem lift_levels {ι : Type} [Nonempty ι] (L : ι → T.Level) (h : Directed (· ≤ ·) L)
    (x : ∀ i, (L i).K)
    (hx : ∀ i j (h : L i ≤ L j), Level.projOfLE h (x j) = x i) :
    ∃ k, ∀ i, (L i).proj k = x i := by
  let F := fun i => {k | (L i).proj k = x i}
  have hc (i) : IsClosed (F i) :=
    isClosed_eq (L i).proj.continuous continuous_const
  have hd : Directed (· ⊇ ·) F := by
    have rev {i j} (h : L i ≤ L j) : F j ⊆ F i := by
      intro k hk
      change (L j).proj k = x j at hk
      change (L i).proj k = x i
      rw [← Level.projOfLE_proj h, hk]
      exact hx i j h
    intro i j
    obtain ⟨k, a, b⟩ := h i j
    exact ⟨k, rev a, rev b⟩
  obtain ⟨k,hk⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hd
    (fun i => (L i).proj_surjective (x i)) (fun i => (hc i).isCompact) hc
  exact ⟨k, Set.mem_iInter.mp hk⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
