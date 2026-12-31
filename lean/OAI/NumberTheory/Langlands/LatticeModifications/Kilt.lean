module

public import OAI.NumberTheory.Langlands.Fringe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shop

/-!
# CT stock

Change a lane by gaining the line of flight.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open scoped Matrix

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S] (s : Step n E)

def vane (v : s.UpperIdx → R) := s.aim (s.upper (if s.down then -v else v))

lemma vane_apply (rank : s.rank = 1) (v : s.UpperIdx → R) (i j) :
    (s.vane v).val i j = (if i = j then 1 else 0) +
      if j = s.headFin then (s.wing *ᵥ v) i else 0 := by
  have e := aim_upper rank (if s.down then -v else v) i j
  rw [Matrix.one_apply,show (if s.down then -(if s.down then -v else v) else _) = v
    from by split <;> simp] at e
  exact e

def kilt (v w : s.UpperIdx → R) : Gauge n E R :=
  fun _ => MGL.transpose (s.vane (-w)) * s.vane v

lemma wing_dot (rank : s.rank = 1) (v w : s.UpperIdx → R) :
    (s.wing *ᵥ v) ⬝ᵥ (s.wing *ᵥ w) = v ⬝ᵥ w := by
  have e : s.wingᵀ * s.wing = (1 : Matrix _ _ R) := by
    ext i j
    simp [Matrix.mul_apply,wing,(hole_injective rank).eq_iff,Matrix.one_apply]
    simp only [eq_comm]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,e,Matrix.one_mulVec]

lemma kilt_column (rank : s.rank = 1) (v w : s.UpperIdx → R) (h : v ⬝ᵥ w = 1)
    (i : Fin n) :
    Gauge.matrix (s.kilt v w) s.factor i s.headFin = (s.wing *ᵥ v) i := by
  change (((s.vane (-w)).val)ᵀ * (s.vane v).val) _ _ = _
  have zero (t : s.UpperIdx → R) : (s.wing *ᵥ t) s.headFin = 0 := by
    simp [Matrix.mulVec,dotProduct,wing,(hole_ne rank _).symm]
  have pair : ∑ k, (s.wing *ᵥ (-w)) k * (s.wing *ᵥ v) k = -1 := by
    rw [← dotProduct, wing_dot _ rank, dotProduct_comm, dotProduct_neg,h]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,vane_apply _ rank,↓reduceIte]
  split
  · subst i
    rw [zero]
    simp only [add_mul,mul_add,Finset.sum_add_distrib,pair]
    simp [zero]
  · simp [*]

lemma map_kilt (rank : s.rank = 1) (φ : R →+* S)
    (v w : s.UpperIdx → R) (v' w' : s.UpperIdx → S)
    (hv : ∀ i, v' i = φ (v i)) (hw : ∀ i, w' i = φ (w i)) :
    Gauge.map φ (s.kilt v w) = s.kilt v' w' := by
  funext e
  apply Units.ext
  ext i j
  change φ (((s.vane (-w)).valᵀ * (s.vane v).val) i j) =
    ((s.vane (-w')).valᵀ * (s.vane v').val) i j
  simp [Matrix.mul_apply,vane_apply _ rank,Matrix.mulVec,wing,dotProduct,apply_ite φ,hv,hw]

end OAI.NumberTheory.Langlands.LatticeModifications.Step

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG _root_.CategoryTheory Cable _root_.OAI.NumberTheory.Langlands.Witt Step
open scoped Matrix

variable {R : Roster} (S : Shape R) (j : S.Panel)
  {A : R.Alg} [PerfectRing A R.p] {l : ℕ∞} (h : 1 ≤ l)

/-- Lane to modify. -/
def flightSocket :=
  if (S.fringeStep j).down then (S.dstLead j.1 j.2).socket.dual
    else (S.dstLead j.1 j.2).socket

private lemma flight_plain (g : (S.gd ⊤).arr A) :
    ∃ u, Gauge.laurent u = (S.dstLead j.1 j.2).socket.wire g ∧
      Gauge.map WittVector.constantCoeff u =
        Edge.dst (S.fringeEdge j ((S.forgetMap h).arr.app
          ((S.forgetMap le_top).arr.app g))) := by
  let t := S.dstLead j.1 j.2
  refine ⟨Gauge.map (R.unjet A) (t.act g.actor), rfl, ?_⟩
  have e : WittVector.constantCoeff.comp (R.unjet A) =
      ((R.res₁ A).comp (JetRing.lower h)).comp (JetRing.lower le_top) := by
    apply RingHom.ext
    intro x
    obtain ⟨x,rfl⟩ := JetRing.of_surjective x
    simp [Ground.res₁, WittVector.constantCoeff_apply, Ground.unjet_of, JetRing.residue_of]
  exact congrArg (fun f => Gauge.map f (t.act g.actor)) e

lemma flight_res (g : (S.gd ⊤).arr A) (u)
    (hu : Gauge.laurent u = (S.flightSocket j).wire g) :
    Gauge.matrix (Gauge.map WittVector.constantCoeff u) (S.fringeStep j).factor =
      (S.fringeStep j).aimMat
        (Edge.dst (S.fringeEdge j ((S.forgetMap h).arr.app
          ((S.forgetMap le_top).arr.app g)))) := by
  obtain ⟨v,hv,hv'⟩ := flight_plain S j h g
  rw [← hv']
  change _ = ((S.fringeStep j).aim _).val
  unfold flightSocket at hu
  unfold Step.aim
  split
  next d =>
    rw [ite_eq_left d] at hu
    have : u = Gauge.contra v := Gauge.laurent_injective (hu.trans (congrArg Gauge.contra hv.symm))
    subst u
    rfl
  next d =>
    rw [ite_eq_right d] at hu
    have : u = v := Gauge.laurent_injective (hu.trans hv.symm)
    subst u
    rfl

namespace Halo

variable {S j} {X : Space R.k} {G : GD X} (H : S.Halo j G)

def rot {A : R.Alg} (x : X A) :=
  (S.fringeStep j).kilt (H.v x) (H.w x)

def jump (x : X A) :=
  Gauge.jump R.p (S.fringeStep j).factor (S.fringeStep j).headFin (H.rot x)

variable {f : X ⟶ S.atlas l} (F : G.Map (S.gd l) f)

def kiltGain (flies : H.Flies (F.trans (S.forgetMap h)).arr) (rank : S.RankOne) :
    ((S.flightSocket j).pull (canopy.highMap F)).Gain
      (S.fringeStep j).factor (S.fringeStep j).headFin where
  B y := H.rot ((canopy.down f).app y)
  map φ y := by
    rw [(canopy.down f).naturality]
    exact map_kilt _ (S.fringeStep_rank j rank) _ _ _ _ _ (H.map_v φ _) (H.map_w φ _)
  c := H.charge.pull (canopy.downMap F)
  law g u hu i := by
    let a := (canopy.downMap F).arr.app g
    let b := (canopy.highMap F).arr.app g
    have e : F.arr.app a = (S.forgetMap le_top).arr.app b := g.prop
    have hv := flight_res S j h b u hu
    rw [← e] at hv
    rw [map_mul, Pi.mul_apply, hv, Matrix.mul_apply]
    unfold rot
    simp only [kilt_column _ (S.fringeStep_rank j rank) _ _ (H.biorthogonal _)]
    rw [mul_comm _ ((H.charge.pull _).fn g)]
    exact congrFun (flies a) i

def kiltStock (flies : H.Flies (F.trans (S.forgetMap h)).arr) (rank : S.RankOne) :
    Stock F ((S.flightSocket j).pull (canopy.highMap F)) 1 where
  socket := (H.kiltGain h F flies rank).socket
  pass := (H.kiltGain h F flies rank).pass
  matrix := H.jump
  cost := H.charge.line.cls
  narrow := (H.kiltGain h F flies rank).narrow
  T_eq _ := rfl
  clerk := .gain (H.kiltGain h F flies rank)

end Halo

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
