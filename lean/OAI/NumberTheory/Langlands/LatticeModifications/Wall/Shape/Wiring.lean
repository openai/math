module

public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lead
public import OAI.NumberTheory.Langlands.LatticeModifications.WallCable
import OAI.NumberTheory.Langlands.LatticeModifications.TagsResidue

/-!
# Matrix atlas wiring

At infinite level on the residual atlas, make sockets at each vertex,
wired by the trip law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open CategoryTheory AG Profile

variable {R : Roster} (S : Shape R)

open _root_.OAI.NumberTheory.Langlands.Witt Cable

variable {S} {n : ℕ} {E : Type} {A : R.Alg} [PerfectRing A R.p]

lemma bounded_jetRat (x : Gauge n E (R.Jet ⊤ A)) :
    (Gauge.map (R.jetRat A) x).Bounded 0 :=
  Gauge.bounded_laurent (Gauge.map (R.unjet A) x)

/-- Socket at a frame. -/
def Lead.socket (v : S.Lead n E) : Socket R.p (S.gd ⊤) n E where
  wire g := Gauge.map (R.jetRat _) (v.act g.actor)
  map φ g := (congrArg (fun z => Gauge.map z (v.act g.actor)) (R.map_jetRat φ)).trans
    (congrArg (Gauge.map (R.jetRat _)) (v.map φ g.actor))
  comp g h _ := by rw [← map_mul, ← map_mul]; rfl
  integral _ := bounded_jetRat _

lemma socket_one : (1 : S.Lead n E).socket = 1 := Socket.ext fun _ => map_one _

variable (S) (i : R.I)

lemma socket_start_back :
    (S.endLead i).socket = (S.startLead i).socket.back R.σ 1 := by
  refine Socket.ext ?_
  intro A inst g
  let x := (S.endLead i).act g.actor
  have e : Gauge.map (R.jetRat A) (twist _ _ _ x) =
      R.ratF A (Gauge.map (R.jetRat A) x) :=
    congrArg (fun z => Gauge.shiftMap R.σ z x) (R.jetRat_twist A)
  change Gauge.map (R.jetRat A) x = Gauge.back R.σ 1 (Gauge.map (R.jetRat A) (twist _ _ _ x))
  rw [e]
  generalize Gauge.map (R.jetRat A) x = y
  rw [Gauge.back, Ground.ratF, ← Gauge.shiftMap_comp_apply, ← Laurent.map_comp,
    ← pfrobPow_one, ← pfrobPow_add]
  rw [Nat.cast_one, neg_add_cancel, pfrobPow_zero, Laurent.map_id, Equiv.self_trans_symm]
  rfl

def lastPass : Pass (S.vertexLead i (Fin.last _)).socket (S.endLead i).socket where
  T x := Gauge.map (R.jetRat _) (x i).last
  map φ x := congrArg (fun z => Gauge.map z (x i).last) (R.map_jetRat φ)
  act g := by
    simpa only [map_mul] using!
      congrArg (Gauge.map (R.jetRat _)) (S.pass_last i g.fits g.src)

lemma narrow_last : (S.lastPass i).Narrow 0 := by
  intro A inst x; rw [Nat.cast_zero]
  exact bounded_jetRat _

variable (j : (S.profile i).Panel)

def beforePass : Pass (S.prevLead i j).socket (S.srcLead i j).socket where
  T x := Gauge.map (R.jetRat _) ((x i).before j)
  map φ x := congrArg (fun z => Gauge.map z ((x i).before j)) (R.map_jetRat φ)
  act g := by
    simpa only [map_mul] using!
      congrArg (Gauge.map (R.jetRat _)) (S.pass_before i j g.fits g.src)

lemma narrow_before : (S.beforePass i j).Narrow 0 := by
  intro A inst x; rw [Nat.cast_zero]
  exact bounded_jetRat _

def edgePass : Pass (S.srcLead i j).socket (S.dstLead i j).socket where
  T _ := ((S.profile i).step j).diag (Laurent.pu ..)
  map φ _ := by
    rw [Step.map_diag]
    congr 1
    exact Units.ext (map_natCast (Laurent.map φ.hom.toRingHom) R.p)
  act {A} _ g := by
    have h : R.jetRat A (S.tags ⊤ 0 ⟨i,j⟩) = (Laurent.pu R.p A).val :=
      R.jetRat_tag_zero
    rw [← Step.across_iff_diag]
    exact (Step.Edge.map _ h ((Changes.Fit.actor g.fits i).edge j)).across

lemma narrow_edge : (S.edgePass i j).Narrow 1 := by
  intro A inst x; rw [Nat.cast_one]
  exact Step.bounded_diag_p _

def movePass : Pass (S.prevLead i j).socket (S.dstLead i j).socket :=
  (S.beforePass i j).comp (S.edgePass i j)

lemma narrow_move : (S.movePass i j).Narrow 1 :=
  (S.narrow_before i j).comp (S.narrow_edge i j)

def pathPass (v : (S.profile i).Vertex) :
    Pass (S.startLead i).socket (S.vertexLead i v).socket :=
  Fin.induction (.refl _) (fun j r => r.comp (S.movePass i (.inl j))) v

lemma narrow_path (v : (S.profile i).Vertex) :
    (S.pathPass i v).Narrow v.val := by
  induction v using Fin.induction with
  | zero => exact Pass.narrow_refl
  | succ j ih => exact ih.comp (S.narrow_move i (.inl j))

lemma T_pathPass (v : (S.profile i).Vertex) (x : S.atlas ⊤ A) :
    (S.pathPass i v).T x =
      (VertexData.map (R.jetRat A) (x i)).travel (fun _ => Laurent.pu ..) v := by
  induction v using Fin.induction with
  | zero => rfl
  | succ j ih => rw [VertexData.travel_succ, ← ih]; rfl

def tripPass : Pass (S.startLead i).socket (S.endLead i).socket :=
  (S.pathPass i (Fin.last _)).comp (S.lastPass i)

lemma narrow_trip : (S.tripPass i).Narrow (S.profile i).word.length :=
  (S.narrow_path i _).comp (S.narrow_last i)

def originCable : Cable R.p (S.gd ⊤) R.n R.E R.σ 1 where
  socket := (S.startLead i).socket
  pass := (S.tripPass i).cast rfl (S.socket_start_back i)

lemma T_originCable (x : S.atlas ⊤ A) :
    (S.originCable i).T x = S.trip x i := by
  rw [trip, VertexData.trip, ← S.T_pathPass]; rfl

lemma narrow_origin : (S.originCable i).Narrow (S.profile i).word.length := S.narrow_trip i

/-- Cable at a vertex. -/
def vertexCable (v : (S.profile i).Vertex) : Cable R.p (S.gd ⊤) R.n R.E R.σ 1 :=
  (S.originCable i).place (S.pathPass i v)

lemma narrow_vertex (v : (S.profile i).Vertex) :
    (S.vertexCable i v).Narrow (3 * (S.profile i).word.length) := by
  apply ((S.originCable i).narrow_place (S.narrow_origin i) (S.narrow_path i v)).mono
  have := Nat.lt_succ_iff.mp v.isLt
  omega

variable (k : (S.profile i).Aux)

def auxPass : Pass 1 (S.dstLead i (.inr k)).socket :=
  (S.movePass i (.inr k)).cast socket_one rfl

lemma T_auxPass (x : S.atlas ⊤ A) :
    (S.auxPass i k).T x =
      (VertexData.map (R.jetRat A) (x i)).move (fun _ => Laurent.pu ..) (.inr k) := rfl

lemma narrow_auxPass : (S.auxPass i k).Narrow 1 := S.narrow_move i _

/-- Cable after a pure auxiliary move (standard, not dual). -/
def auxCable : Cable R.p (S.gd ⊤) ((S.profile i).dim k + 1) Unit 1 1 :=
  Cable.place 1 (S.auxPass i k)

lemma narrow_aux : (S.auxCable i k).Narrow 2 :=
  Cable.narrow_place 1 Cable.narrow_one (S.narrow_auxPass i k)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
