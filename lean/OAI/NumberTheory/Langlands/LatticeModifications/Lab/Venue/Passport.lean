module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Arrows transporting fares
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

open CategoryTheory DG

variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν}

namespace Venue

/-- An enhanced functor class takes fares along the indicated route. -/
structure Passport (A : L.Venue) (B : M.Venue) (p : Route ι κ) (r : ℝ)
    (F : A.C ⟶ B.C) : Prop where
  safe : p.Safe L M
  quotes {z} : z ∈ L.ctube → A.P.Quotes B.P F.obj z (p z) r

/-- A price function on the target for use along an admissible route. -/
def newPrice (B : M.Venue) (p : Route ι κ) (z) :=
  B.P.price (B.P.redeem (p z))

namespace Passport

variable {A : L.Venue} {B : M.Venue} {C : N.Venue}
  {p : Route ι κ} {q : Route κ ν} {r s : ℝ}
  {F : A.C ⟶ B.C} {G : B.C ⟶ C.C} {d e : ℕ}
  {z : ι → ℂ} {w : κ → ℂ}

theorem pos (f : A.Passport B p r F) : 0 < r :=
  (f.quotes L.zero_mem_ctube).pos

theorem open_quotes (f : A.Passport B p r F) (hz : z ∈ L.tube) :
    A.P.Quotes B.P F.obj z (p z) r :=
  f.quotes (L.tube_subset_ctube hz)

theorem refl (A : L.Venue) : A.Passport A (.id ι) 1 (𝟙 A.C) :=
  ⟨(Route.enters_id L).toSafe, fun _ => .identity _ _⟩

theorem comp (f : A.Passport B p r F) (g : B.Passport C q s G) :
    A.Passport C (q.comp p) (r*s) (F ≫ G) :=
  ⟨g.safe.comp f.safe,
   fun hz => (f.quotes hz).comp (g.quotes (f.safe.maps_closed hz))⟩

theorem cancel (g : B.Passport C q s G) (hp : p.Safe L M)
    (h : A.Passport C (q.comp p) (r*s) (F ≫ G)) :
    A.Passport B p r F :=
  ⟨hp, fun hz => (g.quotes (hp.maps_closed hz)).cancel_comp (h.quotes hz)⟩

theorem inv {A' : L.Venue} {F : A.C ⟶ A'.C} [IsIso F]
    (f : A.Passport A' (.id ι) r F) :
    A'.Passport A (.id ι) r⁻¹ (CategoryTheory.inv F) := by
  apply f.cancel f.safe
  rw [inv_mul_cancel₀ f.pos.ne', IsIso.inv_hom_id]
  exact refl _

theorem extend [Finite ι] (a : A.P.Bench d) (b : B.P.Bench e)
    (hp : p.Safe L M) (f : ∀ z ∈ L.tube, A.P.Quotes B.P F.obj z (p z) r) :
    A.Passport B p r F :=
  ⟨hp, fun hz => Chart.Quotes.extend a b continuous_id p.continuous L.tube_subset_ctube
    (fun _ h => hp.maps_closed (L.tube_subset_ctube h)) f hz⟩

theorem shows (f : A.Passport B p r F) (a : A.P.Bench d) (b : B.P.Bench e)
    (hz : z ∈ L.tube) (hw : B.P.Redeems (p z) w) :
    F.Shows (A.P.price z) (B.P.price w) r :=
  (hw.quotes.mp (f.open_quotes hz)).shows a b hz hw.mem

theorem shows_new (f : A.Passport B p r F) (a : A.P.Bench d) (b : B.P.Bench e)
    (hp : B.P.Admits L p) (hz : z ∈ L.tube) :
    F.Shows (A.P.price z) (B.newPrice p z) r :=
  f.shows a b hz (hp.spec hz)

theorem of_shows [Finite ι] (a : A.P.Bench d) (b : B.P.Bench e)
    (hp : p.Enters L M)
    (f : ∀ z ∈ L.tube, F.Shows (A.P.price z) (B.P.price (p z)) r) :
    A.Passport B p r F :=
  extend a b hp.toSafe fun z hz => (f z hz).quotes a b hz (hp.maps hz)

theorem of_new [Finite ι] (a : A.P.Bench d) (b : B.P.Bench e)
    (hp : B.P.Admits L p)
    (f : ∀ z ∈ L.tube, F.Shows (A.P.price z) (B.newPrice p z) r) :
    A.Passport B p r F :=
  extend a b hp.safe fun z hz =>
    (hp.spec hz).quotes.mpr ((f z hz).quotes a b hz (hp.spec hz).mem)

variable [Price.InitialAPI] {k : ℝ} {w' : κ → ℂ}

theorem change_toll (b : B.P.Bench e) (hw : w ∈ M.tube)
    (hw' : w' ∈ M.tube) (hs : 0 ≤ s) (fit : M.FitsC (w'-w) (s • im w)) :
    DMap.Toll (𝟙 B.C) (B.P.price w) (B.P.price w') (6*e*(1+s)) where
  sends := ((b.disp hw hw').sends.of_iso (DMap.hId B.C).symm).mono (by
    nlinarith [show (0:ℝ) ≤ e by positivity])
  mass X := by
    rw [(B.P.price w').mass_iso (DMap.objId _ X)]
    exact b.mass_cost hw hw' hs fit _

theorem toll (f : A.Passport B p r F)
    (a : A.P.Bench d) (b : B.P.Bench e)
    (hk : 0 ≤ k) (hr : r ≤ Real.exp k) (hz : z ∈ L.tube)
    (hw : B.P.Redeems (p z) w)
    (hw' : w' ∈ M.tube) (hs : 0 ≤ s) (fit : M.FitsC (w'-w) (s • im w)) :
    F.Toll (A.P.price z) (B.P.price w') (k + 6*e*(1+s)) := by
  simpa using ((f.shows a b hz hw).toll hk hr).trans (change_toll b hw.mem hw' hs fit)

theorem toll_inv [IsIso F] (f : A.Passport B p r F)
    (a : A.P.Bench d) (b : B.P.Bench e)
    (hk : 0 ≤ k) (hr : r⁻¹ ≤ Real.exp k) (hz : z ∈ L.tube)
    (hw : B.P.Redeems (p z) w)
    (hw' : w' ∈ M.tube) (hs : 0 ≤ s) (fit : M.FitsC (w-w') (s • im w')) :
    (CategoryTheory.inv F).Toll (B.P.price w') (A.P.price z) (k + 6*e*(1+s)) := by
  rw [add_comm]
  simpa using (change_toll b hw' hw.mem hs fit).trans ((f.shows a b hz hw).inv.toll hk hr)

end Passport
end Venue
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
