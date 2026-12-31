module

public import OAI.NumberTheory.Langlands.LatticeModifications.FrameGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Jet

/-! # Frames as coordinates on jets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LatFr
open AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {l m : ℕ∞}
variable {R S : Type} [CommRing R] [CommRing S]
variable {L : Lat p n R} {M : Lat p n S}

/-- Frame coordinates on a jet. We allow a flexible argument to simplify
the use of dependent types. -/
def jetEquiv (x : LatFr p n l R) (h : x.lat = L) :
    L.Jet l ≃ₗ[JetRing p l R] (Fin n → JetRing p l R) :=
  h ▸ (x.lat.isBC_jet l).compare x.bc

lemma jetEquiv_jet (x : LatFr p n l R) (h : x.lat = L)
    (a : Lat.Vec p n R) (ha hx) :
    x.jetEquiv h (L.jet l ⟨a,ha⟩) = x.coord ⟨a,hx⟩ := by
  subst L
  exact (x.lat.isBC_jet l).compare_apply x.bc _

@[simp] lemma jetEquiv_jet' (x : LatFr p n l R) (a : x.lat.sub) :
    x.jetEquiv rfl (x.lat.jet l a) = x.coord a :=
  jetEquiv_jet ..

lemma jetEquiv_injective (x y : LatFr p n l R) (hx : x.lat = L) (hy : y.lat = L)
    (e : x.jetEquiv hx = y.jetEquiv hy) : x = y := by
  subst L
  refine ext hy.symm (fun a ha hb ↦ ?_)
  rw [← jetEquiv_jet' x, e]
  exact jetEquiv_jet ..

def ofJetEquiv (e : L.Jet l ≃ₗ[JetRing p l R] (Fin n → JetRing p l R)) :
    LatFr p n l R :=
  ⟨L, _, (IsBC.equiv e).comp (L.isBC_jet l)⟩

@[simp] lemma ofJetEquiv_lat (e : L.Jet l ≃ₗ[JetRing p l R] (Fin n → JetRing p l R)) :
    (ofJetEquiv e).lat = L := rfl

@[simp] lemma jetEquiv_ofJetEquiv
    (e : L.Jet l ≃ₗ[JetRing p l R] (Fin n → JetRing p l R)) :
    (ofJetEquiv e).jetEquiv (ofJetEquiv_lat e) = e := by
  apply LinearEquiv.ext
  intro a
  obtain ⟨a,rfl⟩ := L.jet_surjective l a
  exact jetEquiv_jet' (ofJetEquiv e) a

lemma jetEquiv_act (x : LatFr p n l R) (h : x.lat = L) (g) (v : L.Jet l) :
    (x.act g).jetEquiv h v = MatUnit.aut g (x.jetEquiv h v) := by
  subst L
  obtain ⟨v,rfl⟩ := x.lat.jet_surjective l v
  rw [jetEquiv_jet']
  exact jetEquiv_jet' (x.act g) v

lemma jetEquiv_lower (x : LatFr p n m R) (h : x.lat = L) (d : l ≤ m) (v : L.Jet m) :
    (x.lower d).jetEquiv h (L.lowerJet d v) = JetRing.lower d ∘ x.jetEquiv h v := by
  subst L
  obtain ⟨v,rfl⟩ := x.lat.jet_surjective m v
  rw [Lat.lowerJet_jet, jetEquiv_jet']
  exact jetEquiv_jet' (x.lower d) v

variable [ZeroCast S p] [PerfectRing S p]
variable (x : LatFr p n l R) (hx : x.lat = L)
  (f : R →+* S) (y : LatFr p n l S) (hy : y.lat = M)

lemma jetEquiv_map (h : L.map f = M) (e : x.map f = y) (v : L.Jet l) :
    y.jetEquiv hy (Lat.jetMap l f h v) = JetRing.map f ∘ x.jetEquiv hx v := by
  subst L M y
  obtain ⟨a,rfl⟩ := x.lat.jet_surjective l v
  rw [jetEquiv_jet' x, Lat.jetMap_jet h _ (x.lat.baseMap f a) rfl]
  exact (jetEquiv_jet' (x.map f) (x.lat.baseMap f a)).trans (funext fun _ ↦ map_coord f x a _ _)

lemma map_of_jetEquiv (h : L.map f = M)
    (e : ∀ v, y.jetEquiv hy (Lat.jetMap l f h v) = JetRing.map f ∘ x.jetEquiv hx v) :
    x.map f = y := by
  subst L M
  apply map_eq _ _ _ h
  intro a ha i
  have z := e (x.lat.jet l a)
  rw [Lat.jetMap_jet _ _ ⟨_,ha⟩ rfl, jetEquiv_jet', jetEquiv_jet'] at z
  exact congrFun z i

end OAI.NumberTheory.Langlands.LatticeModifications.LatFr
