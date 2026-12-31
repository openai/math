module

public import OAI.NumberTheory.Langlands.LatticeModifications.TellerBerth
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Footing
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.TillLink

/-!
# Berth crossings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open DG _root_.CategoryTheory PIT Wall Lab

namespace Berth

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {I' D' σ' : Type} [AddCommGroup D'] [Finite σ']
    {R' : Roster} {S' : Wall.Shape R'} {Q : Counter S' σ'} {M' : Machine I'}
    (b : Berth M D P) (c : Berth M' D' Q)

structure On (n : ℕ) : Prop where
  bond : P.Bond b.B.edict b.bill
  polished : b.B.Polished P.footing.cone n

abbrev Paid := P.FullBond b.B.edict b.bill

abbrev scene := b.B.scene P.footing.cone

/-- A seed map is compatible with all the turnbills. -/
def Gangway (f : P.dir.desk.Hom Q.dir.desk)
    (g : b.B.seeds.Map c.B.seeds) : Prop :=
  ∃ (i : b.B.grove.graph.Map c.B.grove.graph)
    (j : (PIT.relief b.B.edict.head.eff).Map (PIT.relief c.B.edict.head.eff)),
    g = i.box j ∧ ∀ d y, j.obj (y - b.bill d) = j.obj y - c.bill (f.depth d)

def Reaches (f : P.dir.desk.Hom Q.dir.desk)
    (g : b.B.seeds.Map c.B.seeds) : Prop :=
  ∀ m a, b.scene.Sold m (c.till a).home f.route (c.seed.pre g)

structure Opens {A : Scene (orthant σ)} (i : A.seed.Map b.B.seeds)
    (K : A.Kiosk P.dir) : Prop where
  ready : K.Ready
  crosses {I' D' σ' : Type} [AddCommGroup D'] [Finite σ']
    {R' : Roster} {S' : Wall.Shape R'} {Q : Counter S' σ'} {M' : Machine I'}
      {c : Berth M' D' Q} {n}
      {f : P.dir.desk.Hom Q.dir.desk} {g}
      (v : c.On n) (w : b.Gangway c f g) (r : b.Reaches c f g)
      (s : f.route.Safe P.dir.cone Q.dir.cone) (a) :
    K.Crosses f (c.till a) (c.seed.pre (i.comp g))

structure Serving (n : ℕ) : Prop where
  feasible : b.feasible
  valid : b.Paid → ∀ a, (b.till a).Valid n
  opens {A : Scene (orthant σ)} (i : A.seed.Map b.B.seeds) :
    ∃ K, b.Opens i K
  sold {J E κ : Type} [AddCommGroup E]
      {N : Machine J} {X : Playbill N E κ}
      {L : Lab κ} {p : Route κ P.ι} {g : X.seeds.Map b.B.seeds} {k r}
      (h : TillLink X b.B g L p r)
      (u : X.Polished L k)
      (s : p.Safe L P.cone)
      (m a) :
    (X.scene L).SoldAt m (b.till a).home p (b.seed.pre g) r

end Berth

class BerthLaw : Prop where
  serving {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
      {b : Berth M D P} {n} :
    b.On n → b.Serving n

namespace Berth

variable [BerthLaw]
    {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {I' D' σ' : Type} [AddCommGroup D'] [Finite σ']
    {R' : Roster} {S' : Wall.Shape R'} {Q : Counter S' σ'} {M' : Machine I'}
    {b : Berth M D P} {c : Berth M' D' Q}
    {A : Scene (orthant σ)} {i : A.seed.Map b.B.seeds}
    {B : Scene (orthant σ')} {j : B.seed.Map c.B.seeds}
    {K : A.Kiosk P.dir} {n k : ℕ}

theorem On.serving (h : b.On n) : b.Serving n :=
  BerthLaw.serving h

theorem On.feasible (h : b.On n) : b.feasible :=
  h.serving.feasible

/-- Validity follows from being paid and the login from the underlying scene. -/
theorem On.valid (h : b.On n) (p : b.Paid)
    {m} (a : A.Sold m (b.till h.feasible).home P.dir.old (b.seed.pre i)) :
    (b.passbook A i).Valid m n := by
  rw [passbook_eq _ _ _ h.feasible]
  exact ⟨‹_›,h.serving.valid p _,a⟩

variable {f : P.dir.desk.Hom Q.dir.desk} {g : b.B.seeds.Map c.B.seeds}

theorem Reaches.of_link (u : b.On n) (v : c.On k)
    (s : f.route.Safe P.dir.cone Q.dir.cone)
    {r} (h : TillLink b.B c.B g P.footing.cone f.route r) :
    b.Reaches c f g := by
  have z : (Route.id _).Safe P.footing.cone P.dir.cone :=
    (Route.Enters.of_maps (fun _ e => u.bond.healthy.tube_footing e)).toSafe
  intro m a
  exact (v.serving.sold h u.polished (s.comp z) m a).sold


/-- Data for one leg. -/
def Voyage (b : Berth M D P) (c : Berth M' D' Q)
    {A : Scene (orthant σ)} (i : A.seed.Map b.B.seeds)
    {B : Scene (orthant σ')} (j : B.seed.Map c.B.seeds)
    (t : A.seed.Map B.seed)
    (f : P.dir.desk.Hom Q.dir.desk) :=
  ∃ g, b.Gangway c f g ∧ b.Reaches c f g ∧ i.comp g = t.comp j

namespace Voyage

variable {t : A.seed.Map B.seed} (e : b.Voyage c i j t f)
    (z : b.Opens i K) (v : c.On k) {p : Route σ σ'} (d : P.dir.Pass Q.dir p f)
include e z v d

lemma crosses : K.Crosses f (c.passbook B j).till ((c.passbook B j).seed.pre t) := by
  obtain ⟨g,w,r,s⟩ := e
  rw [passbook_eq _ _ _ v.feasible]
  change K.Crosses f (c.till _) (c.seed.pre (t.comp j))
  exact s ▸ z.crosses v w r d.finance _

variable [Price.InitialAPI] [BookLaw] [SealLaw]
    {m m' : Seal.Mode} {x : P.dir.desk.Script}

theorem iff_pays (a : A.Ready) (u : (B.sec m').Staffed)
    (h : (c.passbook B j).Valid m' k) (l : P.dir.Eligible x) {y} :
    A.Tender m (B.sec m') p ((B.gen m').pre t) ((c.passbook B j).issue m' (f.script x)) y ↔
      K.Pays m x y :=
  (e.crosses z v d).issue_iff a z.ready d u h l

omit e z v d


theorem pays {Q : Counter S' σ} {c : Berth M' D' Q}
    {j : A.seed.Map c.B.seeds} {f : P.dir.desk.Hom Q.dir.desk}
    (e : b.Voyage c i j (.id _) f) (z : b.Opens i K) (v : c.On k)
    (d : P.dir.Pass Q.dir (.id _) f)
    (a : A.Ready) (h : (c.passbook A j).Valid m k) (l : P.dir.Eligible x) :
    K.Pays m x ((c.passbook A j).issue m (f.script x)) :=
  (e.crosses z v d).pays a z.ready d h l

end Voyage
end Berth
end OAI.NumberTheory.Langlands.LatticeModifications.Teller
