module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Writer
import OAI.NumberTheory.Langlands.LatticeModifications.TenderLinear
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.DelayArrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint.SignTrace
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Till
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Drawing a writer from the budget
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG Lab _root_.Filter Topology

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}

namespace Lab.Venue

def draw (V : Venue M) (a : Writer κ) (x : V.C.Obj) : ℂ :=
  a (V.P.χ x)

theorem draw_through {V : Venue M} (v : V.Staffed) (a : Writer κ) :
    V.Through M.base (V.draw a) := by
  have := v.finite
  refine ⟨fun _ _ _ t => by simp only [draw, v.bench.add t, map_add], ?_⟩
  obtain ⟨k,b⟩ := Palm.writer_bound a v M.base_mem
  exact ⟨k,fun x => by rw [v.bench.fare_eq M.base_mem]; exact b x⟩

variable [Finite ι] [BookLaw] {V : Venue M} {p : Route ι κ}
   (v : V.License L p) (a : Writer ι)
include v

theorem License.pull_draw :
    (V.delay L p).pull ((V.defer L p).draw a) = V.draw (promote p a) := by
  funext x
  refine congrArg a (L.ext_on_tube fun z hz => ?_)
  change _ = MvPolynomial.eval _ (p.pull _)
  rw [p.eval_pull, ← v.staffed.bench.fare_Z (L.tube_subset_ctube hz),
    ← v.bench.fare_Z (v.safe.maps_closed (L.tube_subset_ctube hz)),
    (quotes_delay v.stock (L.tube_subset_ctube hz)).fare, one_smul]


theorem License.draw_through :
    V.Through (p L.base) (V.draw (promote p a)) := by
  rw [← v.pull_draw]
  exact (Venue.draw_through v.staffed a).pull_quotes
    (quotes_delay v.stock (L.tube_subset_ctube L.base_mem))

theorem License.late_draw :
    V.late L p (V.draw (promote p a)) = (V.defer L p).draw a := by
  have p' := v.stock.inPrint
  have h := v.draw_through a
  funext x
  obtain ⟨x,⟨e⟩⟩ := p'.valid.exists_rep x
  rw [← (v.late h).isCharge.iso e, ← (Venue.draw_through v.staffed a).isCharge.iso e]
  refine tendsto_nhds_unique ((h.defer.summable p').tendsto p'.valid x)
    ((p'.writer (f := fun _ => a) (fun _ => tendsto_const_nhds) x).congr fun i => ?_)
  exact one_smul ℝ _

end Lab.Venue

variable {A : Scene L} {m : Seal.Mode}

theorem Scene.Sold.draw [Finite ι] [BookLaw] {V : Venue M} {p : Route ι κ} {g}
    (s : A.Sold m V p g) (u : (A.sec m).Staffed) (v : V.License L p)
    (a : Venue.Writer ι) :
    A.Tender m V p g (V.draw (Venue.promote p a)) ((A.sec m).draw a) := by
  obtain ⟨r,_,t⟩ := s
  refine ⟨_,_,t,?_⟩
  rw [v.late_draw]
  have f := Venue.Leg.of_shows u v.staffed t.shows
  funext x
  have e := f.writer u v.staffed.here a x
  rw [Venue.promote_id] at e
  exact (inv_smul_eq_iff₀ f.pos.ne').mpr e

namespace BP

variable {p : Route ι κ} {X : Gadget A M} {r : Spec κ} {k : ℝ} {wage}

theorem Score.exact (s : Score m p X r k wage) (e : r.exact) :
    Credit m p X (some r.writer) k wage :=
  let ⟨_,i,f,t,a⟩ := s
  ⟨_,i,f,t,a.prescribed e⟩

theorem Score.credit [Finite ι] [BookLaw] [SealLaw]
    (s : Score m p X r k wage) (ar : A.Ready) (u : (A.sec m).Staffed)
    (v : X.V.License L p) (a : Venue.Writer ι) (e : r.writer = Venue.promote p a) :
    ∃ k', Credit m p X none k' (wage - (A.sec m).draw a) := by
  obtain ⟨q,i,f,t,b⟩ := s
  have d := v.draw_through a
  have h := (f.through i).sub d
  obtain ⟨_,k'⟩ := h.bound
  refine ⟨_,_,h.isCharge,k',?_,?_⟩
  · have g := (t.sold.draw u v a).smul v d (-1)
    simp only [neg_one_smul] at g
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact t.add g ar v (f.through i) d.neg
  · intro x y w
    rw [← e]
    exact b.change x y w

end BP

end OAI.NumberTheory.Langlands.LatticeModifications
