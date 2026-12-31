module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.LatticeModificationsSceneBasic
import OAI.NumberTheory.Langlands.LatticeModifications.At
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# Section arrows over closed faces

Common extension of `Scene.At` arrows, including entry arrows.
Equality criteria and lifting along displays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab

variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν}

section
variable (A : Scene L) (m : Seal.Mode) (B : M.Venue) (p : Route ι κ)

structure Points (g : A.seed.Rep B.C.Obj) (r : ℝ) (F : (A.sec m).C ⟶ B.C) :
    Prop extends (A.sec m).Passport B p r F where
  gen : Nonempty ((A.gen m).post F.h ≅ g)

/-- The entry arrow with prescribed generator images `g`. -/
def enter (g : A.seed.Rep B.C.Obj) : (A.sec m).C ⟶ B.C :=
  A.go m (B.newPrice p) g

end

/-- Complete for mode. -/
def _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Seated (B : M.Venue) (m : Seal.Mode) : Prop :=
  ∀ ⦃w⦄, w ∈ M.tube → m.Complete (B.P.price w)

variable {A : Scene L} {B : M.Venue} {C : N.Venue} {m : Seal.Mode} {r s : ℝ}
  {p : Route ι κ} {q : Route κ ν} {g g' : A.seed.Rep B.C.Obj}
  {F F' : (A.sec m).C ⟶ B.C} {G : B.C ⟶ C.C}
  {d e : ℕ}

theorem Ready.seated [SealLaw] (h : A.Ready) (m) : (A.sec m).Seated m :=
  fun _ => h.complete m

namespace Points

theorem refl (A : Scene L) (m) :
    A.Points m (A.sec m) (.id ι) (A.gen m) 1 (𝟙 _) :=
  ⟨.refl _, (At.refl A m).gen⟩

theorem post (f : A.Points m B p g r F) (k : B.Passport C q s G) :
    A.Points m C (q.comp p) (g.post G.h) (r*s) (F ≫ G) :=
  ⟨f.toPassport.comp k,
   ⟨(A.gen m).postIso (F.hComp G) ≪≫ Graph.Rep.isoPost f.gen.some G.h⟩⟩

theorem of_iso (f : A.Points m B p g r F) (i : g ≅ g') :
    A.Points m B p g' r F :=
  ⟨f.toPassport, ⟨f.gen.some ≪≫ i⟩⟩

variable (a : (A.sec m).P.Bench d) (b : B.P.Bench e)
include a b

theorem iff_at [Finite ι] (hp : p.Enters L M) :
    A.Points m B p g r F ↔ A.At m (fun z => B.P.price (p z)) g r F :=
  ⟨fun f => ⟨f.gen, fun _ hz => f.shows a b hz (.self (hp.maps hz))⟩,
   fun f => ⟨.of_shows a b hp (fun _ hz => f.shows hz), f.gen⟩⟩

variable (hp : B.P.Admits L p)
include hp

theorem at_new (f : A.Points m B p g r F) :
    A.At m (B.newPrice p) g r F :=
  ⟨f.gen, fun _ => f.shows_new a b hp⟩

theorem of_new [Finite ι] (f : A.At m (B.newPrice p) g r F) :
    A.Points m B p g r F :=
  ⟨.of_new a b hp (fun _ hz => f.shows hz), f.gen⟩

end Points

namespace Ready

variable [SealLaw] (h : A.Ready) (k : B.Seated m)
    (a : (A.sec m).P.Bench d) (b : B.P.Bench e)
    (hp : B.P.Admits L p)
include h k a b hp

theorem points_unique (f : A.Points m B p g r F)
    (f' : A.Points m B p g s F') : F = F' :=
  h.unique (fun _ hz => k (hp.spec hz).mem) (f.at_new a b hp) (f'.at_new a b hp)

theorem enter_eq (f : A.Points m B p g r F) :
    A.enter m B p g = F :=
  h.go_eq (fun _ hz => k (hp.spec hz).mem) (f.at_new a b hp)

variable [Finite ι]

theorem points (f : A.Match m (B.newPrice p) g r) :
    A.Points m B p g r (A.enter m B p g) :=
  .of_new a b hp (h.transfer (fun _ hz => k (hp.spec hz).mem) f)

/-- Lift entry from a recipient that displays the same fares; one can use
e.g. a book on the earlier lab and a carrier comparison of venues. -/
theorem points_lift (kc : C.Seated m) {cdeg : ℕ} (c : C.P.Bench cdeg)
    {p' : Route ι ν} (hp' : C.P.Admits L p')
    (j : ∀ z ∈ L.tube, B.P.Quotes C.P G.obj (p z) (p' z) s)
    {F : (A.sec m).C ⟶ C.C}
    (f : A.Points m C p' (g.post G.h) (r*s) F) :
    A.Points m B p g r (A.enter m B p g) ∧ A.enter m B p g ≫ G = F := by
  have hd : ∀ ⦃z⦄, z ∈ L.tube → G.Shows (B.newPrice p z) (C.newPrice p' z) s := by
    intro z hz
    refine Chart.Quotes.shows ?_ b c (hp.spec hz).mem (hp'.spec hz).mem
    refine ⟨(j z hz).pos, fun X => ?_⟩
    rw [← (hp.spec hz).fare, ← (hp'.spec hz).fare, (j z hz).fare]
  obtain ⟨ha,eq⟩ := h.lift (fun _ hz => k (hp.spec hz).mem)
    (fun _ hz => kc (hp'.spec hz).mem) hd (f.at_new a c hp')
  exact ⟨.of_new a b hp ha,eq⟩

end Ready
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
