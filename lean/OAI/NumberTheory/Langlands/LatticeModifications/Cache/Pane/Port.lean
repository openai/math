module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Candidate.Ripe.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Face

/-! X panel via a realizing source on the raw graph and an extension criterion. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}
    {q : Tint t}

/-- Realization of X-source moves on all raw cells, for a family of leases at q. -/
structure Port {r : h.seed → Row M h.X.Obj} (l : ∀ v, LX q v (r v)) where
  base : h.seed ⥤ h.X.Obj
  add : base.Additive
  iso (v : h.seed) : (r v).src ≅ base.obj v
  move {v w} (e : h.Edge v w) :
    MovedX (l v) (l w) e ((iso v).hom ≫ base.map (Shuttle.catchEdge _ _ e) ≫ (iso w).inv)

/-- Funding X: the sources act on all cells; elementary moves extend uniquely to
the cash gauges. -/
structure Tollgate (t : Trolley h M) : Prop where
  ext {q : Tint t} {v w r s} (i : LX q v r) (j : LX q w s) (u u' : r ⟶ s) :
    u.src = u'.src → u = u'
  pass {q : Tint t} {v w r s} {i : LX q v r} {j : LX q w s} {e : h.Edge v w} {u} :
    MovedX i j e u → r.Pass s u
  quiet {q : Tint t} {r : h.seed → Row M h.X.Obj} (l : ∀ v, LX q v (r v)) : Mute r
  src {q : Tint t} {r : h.seed → Row M h.X.Obj} (l : ∀ v, LX q v (r v)) : Nonempty (Port l)

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj Rees.atGens

lemma Tollgate.open [MoritaLaw] (g : Tollgate t) (c : Clear t) (u : t.Rented)
    (q : Tint t) : ∃ n, Nonempty (StampX q n) := by
  choose r hr using fun v => u.X v _ q.2
  let l (v) : LX q v (r v) := (hr v).some
  obtain ⟨p⟩ := g.src l
  let := p.add
  let a : Candidate (X := h.seed) (fun _ : Unit => Row.srcF) :=
    ⟨r, fun _ => p.base, fun _ => p.iso, fun e => g.ext (l _) (l _) _ _ (e ())⟩
  have ripe : a.Ripe := by
    intro v w f
    rcases c.hinge.split f with h | ⟨e, rfl⟩
    · exact ⟨0, Candidate.matches_zero fun _ => show p.base.map f = 0 from by simp [h]⟩
    · obtain ⟨u,hu⟩ := g.pass (p.move e)
      refine ⟨u, fun _ => ?_⟩
      show u.src ≫ (p.iso w).hom = (p.iso v).hom ≫ p.base.map _
      simp [hu]
  obtain ⟨n, ⟨i⟩⟩ := ripe.seed (g.quiet l) fun _ => p.add
  have stamp : XSeal q ripe.make := by
    refine ⟨l, fun {v w} e => ?_⟩
    have k := ripe.matches_map (Shuttle.catchEdge v w e) ()
    change (ripe.make.map _).src ≫ (p.iso w).hom = (p.iso v).hom ≫ p.base.map _ at k
    rw [← Iso.eq_comp_inv, Category.assoc] at k
    rw [k]
    exact p.move e
  exact ⟨n, ⟨stamp.back i⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
