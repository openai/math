module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleTriangle
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# An issue comparison

The main horizontal comparison for financial stages. To see that Bare issues
transport through a given ticket, we factor through a paid venue V. V has an
arrow into each till (second through deferral), comparing marks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook

open CategoryTheory DG Lab

variable {σ τ : Type} {L : Lab σ} {M : Lab τ} {d : Direction L} {e : Direction M}
    {A : Scene L} {B : Scene M}

/-- Criterion for comparing issues between stations or stages. -/
def Rise (P : A.Passbook d) (Q : B.Passbook e)
    (i : Graph.Map A.seed B.seed) (f : d.desk.Hom e.desk) : Prop :=
  ∃ (N : Lab d.desk.ι) (V : Venue N) (g : A.seed.Rep V.C.Obj)
    (F : V.C ⟶ P.till.home.C) (G : V.C ⟶ (Q.till.home.defer N f.route).C) (r : ℝ),
    d.old.Safe L N ∧
    P.till.Showcase V F ∧
    V.Leg (Q.till.home.defer N f.route) N (.id _) (.id _) G r ∧
    P.till.Cross V F Q.till f G ∧
    Nonempty (g.post F.h ≅ P.seed) ∧
    Nonempty (g.post G.h ≅ (Q.seed.pre i).post (Q.till.home.delay N f.route).h)

variable {P : A.Passbook d} {Q : B.Passbook e} {p : Route σ τ}
    {f : d.desk.Hom e.desk} {i : Graph.Map A.seed B.seed}
    {m n : Seal.Mode} {dim dim' : ℕ}

theorem Rise.right [BookLaw] [Price.InitialAPI] [SealLaw]
    (h : P.Rise Q i f) (b : d.Pass e p f)
    (a : A.Ready) (u : P.Valid m dim) (t : Q.till.Valid dim')
    {s} (c : d.Eligible s) :
    A.Tender m Q.till.home (e.old.comp p) (Q.seed.pre i)
      (Q.till.register.pay (f.script s)) (P.issue m s) := by
  have := u.finite
  obtain ⟨N,V,g,F,G,r,k,v,l,w,⟨j⟩,⟨j'⟩⟩ := h
  have z := v.right t.toReady b
  have ha : Q.till.home.Through (f.route (d.old L.base))
      (Q.till.register.pay (f.script s)) := by
    change Q.till.home.Through ((f.route.comp d.old) L.base) _
    rw [b.through]
    exact t.register.through_pass b u.valid.direction c
  have hm := k.maps_closed (L.tube_subset_ctube L.base_mem)
  have hb := z.late_at hm ha
  rw [← b.through, ← z.collect (ha.at_base z hm)]
  apply (a.tender_leg (z.restrict k) (z.staffed.license k) (z.leg.restrict k) hb).mpr
  apply Tender.of_iso _ j'
  rw [← a.tender_leg (v.staffed.license k) (z.staffed.license k) (l.restrict k) hb
    (g := g)]
  rw [w.collect v u.valid t b l c]
  exact (a.tender_leg (v.staffed.license k) u.license (v.leg.restrict k)
    (u.valid.register.through_old c)).mpr ((u.tender s).of_iso j.symm)

theorem Rise.tender [BookLaw] [Price.InitialAPI] [SealLaw]
    (h : P.Rise Q i f) (b : d.Pass e p f)
    (a : A.Ready) (w : (B.sec n).Staffed) (u : P.Valid m dim) (t : Q.Valid n dim')
    {s} (c : d.Eligible s) :
    A.Tender m (B.sec n) p ((B.gen n).pre i)
      (Q.issue n (f.script s)) (P.issue m s) :=
  have := u.finite
  (a.tender_pre (w.license b.safe) t.license i
    (t.valid.register.through_pass b u.valid.direction c) (t.tender _)).mpr
      (h.right b a u t.valid c)

theorem Valid.through_pass [BookLaw] [Price.InitialAPI]
    (t : Q.Valid n dim') (b : d.Pass e p f) (v : d.Valid)
    (w : (B.sec n).Staffed) {s} (c : d.Eligible s) :
    (B.sec n).Through (p L.base) (Q.issue n (f.script s)) :=
  (t.tender _).through_at w t.license (b.safe.maps_closed (L.tube_subset_ctube L.base_mem))
    (t.valid.register.through_pass b v c)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook
