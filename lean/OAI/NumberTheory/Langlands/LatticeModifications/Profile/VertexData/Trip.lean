module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Vertex
public import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset
public import OAI.NumberTheory.Langlands.LatticeModifications.Universal

/-!
# Product of full Witt matrices as a framed chain

One slot, ignoring auxiliaries; the chain has source the standard lattice,
and its vertices are precisely column spans given by partial travels.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData

open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} [Fact p.Prime] {E : Type} {P : Profile n E}

section
variable {A B : Type} [CommRing A] [CommRing B]

/-- Travel matrix at a vertex, interpreted in ghost coordinates. -/
def walker (x : P.VertexData (WittVector p A)) :
    P.Vertex → Gauge n E (Ghost p A) :=
  (map (algebraMap _ _) x).travel (fun _ => Lat.power p A 1)

def finisher (x : P.VertexData (WittVector p A)) : Gauge n E (Ghost p A) :=
  (map (algebraMap _ _) x).trip (fun _ => Lat.power p A 1)

variable (x : P.VertexData (WittVector p A))

@[simp] lemma walker_zero : x.walker 0 = 1 := rfl

lemma walker_succ (i : P.Leg) : x.walker i.succ =
    x.walker i.castSucc * Gauge.map (algebraMap _ _) (x.before (.inl i)) *
      (P.word.get i).diag (Lat.power p A 1) := by
  rw [mul_assoc, walker, travel_succ]
  rfl

lemma finisher_eq : x.finisher =
    x.walker (Fin.last _) * Gauge.map (algebraMap _ _) x.last := rfl

lemma map_walker (f : A →+* B) (i) :
    Gauge.map (Ghost.map f) (x.walker i) = (map (WittVector.map f) x).walker i := by
  rw [walker, map_travel, walker]
  have e : map (Ghost.map (p:=p) f) (map (algebraMap _ _) x) =
      map (algebraMap _ _) (map (WittVector.map f) x) := by
    exact congrArg (fun z => map z x)
      (show (Ghost.map f).comp (algebraMap _ (Ghost p A)) =
        (algebraMap (WittVector p B) _).comp (WittVector.map f) from
        RingHom.ext (Ghost.map_witt f))
  rw [e]
  exact congrArg (fun z => travel _ z i) (funext fun _ => Units.ext (Lat.map_power ..))

lemma map_finisher (f : A →+* B) :
    Gauge.map (Ghost.map f) x.finisher = (map (WittVector.map f) x).finisher := by
  rw [finisher_eq, map_mul, map_walker, finisher_eq, last_map,
    ← Gauge.map_comp_apply, ← Gauge.map_comp_apply]
  congr 3
  exact RingHom.ext (Ghost.map_witt f)

variable [ZeroCast A p] [PerfectRing A p]

lemma edge_walker (i : P.Leg) : Lats.Edge (P.word.get i)
    (Lats.ofFrame (x.walker i.castSucc)) (Lats.ofFrame (x.walker i.succ)) := by
  rw [walker_succ]
  have e := Lats.edge_ofFrame (P.word.get i) (x.walker i.castSucc *
    Gauge.map (algebraMap _ _) (x.before (.inl i)))
  have k : Lats.ofFrame (x.walker i.castSucc) = Lats.ofFrame
      (x.walker i.castSucc * Gauge.map (algebraMap _ _) (x.before (.inl i))) :=
    (Lats.ofFrame_eq_iff ..).mpr ⟨_,rfl⟩
  rwa [k]

private def stop (P : Profile n E) (i : ℕ) : P.Vertex :=
  ⟨min i P.word.length, by omega⟩

/-- Chain from standard lattice. -/
@[no_expose]
def steps : Chain p P.word A where
  src := Lats.std p n E A
  tgt := Lats.ofFrame x.finisher
  v i := Lats.ofFrame (x.walker (stop P i))
  v_zero := by
    rw [show stop P 0 = 0 from Fin.ext (Nat.zero_min _), walker_zero, Lats.ofFrame_one]
  v_last i hi := by
    rw [show stop P i = Fin.last _ from Fin.ext (min_eq_right hi), finisher_eq]
    exact (Lats.ofFrame_eq_iff ..).mpr ⟨_,rfl⟩
  edge i hi := by
    let j : P.Leg := ⟨i, hi⟩
    rw [show stop P i = j.castSucc from Fin.ext (min_eq_left hi.le),
        show stop P (i+1) = j.succ from Fin.ext (min_eq_left hi)]
    exact x.edge_walker j

@[simp]
lemma steps_v (i : P.Vertex) : x.steps.v i = Lats.ofFrame (x.walker i) := by
  change Lats.ofFrame (x.walker (stop P i)) = _
  rw [show stop P i = i from Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))]

@[simp]
lemma steps_src : x.steps.src = Lats.std p n E A := by unfold steps; rfl

lemma steps_tgt : x.steps.tgt = Lats.ofFrame x.finisher := by unfold steps; rfl

lemma map_steps [ZeroCast B p] [PerfectRing B p] (f : A →+* B) :
    Chain.baseChange f x.steps = (map (WittVector.map f) x).steps :=
  Path.ext fun i => (Lats.map_ofFrame f (x.walker (stop P i))).trans
    (congrArg _ (x.map_walker ..))

end

variable {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (σ : E ≃ E) (m : ℕ∞)

def reach (x : P.VertexData (WittVector p A)) :
    uAtlas p k σ P.word m A where
  base := latSpace.std p n E A
  path := x.steps.pt
  clutch := isoJet.pt m (Lats.std p n E A) x.finisher
  src := by rw [Chain.pt_src, steps_src, Lats.pt_std, latSpace.F_std]
  start := by rw [isoJet.src_pt,Lats.pt_std]; rfl
  finish := by rw [isoJet.tgt_pt, Chain.pt_tgt, steps_tgt, Lats.ofFrame_eq]

lemma map_reach (x : P.VertexData (WittVector p A)) (f : A ⟶ B) :
    (uAtlas ..).map f (x.reach σ m) =
      (map (WittVector.map f.hom.toRingHom) x).reach σ m := by
  apply returnLeg.ext (latSpace.map_std ..)
    ((Chain.pt_baseChange f x.steps).symm.trans (congrArg _ (x.map_steps _)))
  change (isoJet ..).map f (isoJet.pt ..) = _
  rw [isoJet.map_pt,Lats.map_std,map_finisher]
  rfl

lemma lower_reach (x : P.VertexData (WittVector p A)) {m' : ℕ∞} (h : m' ≤ m) :
    (returnLeg.lower _ _ _ h).app (x.reach σ m) = x.reach σ m' :=
  returnLeg.ext rfl rfl (isoJet.lower_pt h _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData
