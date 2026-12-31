module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.License.SignLate
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Signed
public import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Compensation across a comparison

To verify a charge relation on a bare scene we can move to fuller pricing
data, factoring through a paid scene. The upper crossing there reduces the
relation to a compatibility of marks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open CategoryTheory DG Collapse Lab

variable {σ τ : Type} {L : Lab σ} {M : Lab τ} {d : Direction L} {e : Direction M}
    {N : Lab d.desk.ι}

/-- Shared marks lift, comparing the showcase to a richer display through
deferral. -/
def Cross (S : Till d) (V : Venue N) (F : V.C ⟶ S.home.C)
    (T : Till e) (f : d.desk.Hom e.desk)
    (G : V.C ⟶ (T.home.defer N f.route).C) : Prop :=
  ∀ c, ∃ m n, Mark.BacksMap m (S.mark c) F ∧ m.BacksMap n G ∧
    Mark.Trace (T.home.deferCat N f.route).bup (fun _ => T.mark (f.depth c)) n

variable {S : Till d} {T : Till e} {V : Venue N} {F : V.C ⟶ S.home.C}
    {p : Route σ τ} {f : d.desk.Hom e.desk} {dim dim' : ℕ}
    {s : d.desk.Script} {G : V.C ⟶ (T.home.defer N f.route).C}

theorem Showcase.right (v : S.Showcase V F) (t : T.Ready dim') (g : d.Pass e p f) :
    T.home.License N f.route :=
  t.staffed.license (g.finance.comp v.enters.toSafe)

theorem Cross.collect [BookLaw] [Price.InitialAPI]
    (c : S.Cross V F T f G) (v : S.Showcase V F)
    (u : S.Valid dim) (t : T.Valid dim')
    (g : d.Pass e p f)
    {r} (k : V.Leg (T.home.defer N f.route) N (.id _) (.id _) G r)
    (b : d.Eligible s) :
    G.collect r (T.home.late N f.route (T.register.pay (f.script s))) =
      F.collect 1 (S.register.pay s) := by
  have w := v.right t.toReady g
  have hy : d.cone.Pos N.unit := by
    simpa [mem_tube, Lab.base] using v.includeTube N.base_mem
  have h : T.home.Through (f.route N.base) (T.register.pay (f.script s)) :=
    t.register.through_finance g b hy
  refine Signed.eq ?_ u v b.sound ((w.late h).isCharge.collect _ _)
  intro x a hx j hj
  obtain ⟨m,n,mf,ng,trace⟩ := c (j • x)
  refine ⟨m,mf,k.sign v.staffed w.staffed.here ng ?_⟩
  rw [Venue.promote_id]
  apply w.sign h trace (v := d.desk.v (j • x)) _ (t.law.self _)
  · rw [Venue.promote_symbol g.at_zero,map_nsmul]
    apply t.ink (f.sound b.sound) _ hj
    exact f.mem_script.mpr ⟨x,a,hx,rfl,rfl⟩
  · rw [← f.v]
    exact t.moves _

end OAI.NumberTheory.Langlands.LatticeModifications.Till
