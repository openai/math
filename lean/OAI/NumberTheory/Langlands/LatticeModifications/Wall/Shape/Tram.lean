module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Traffic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.EditLaw

/-!
Street freshness.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

abbrev keyhole (R : Roster) (n : ℕ∞) :=
  isoBundle n (latSpace.stdHom R.p R.k R.n R.E) (latSpace.stdHom ..)

lemma horn_ends (a : (S.street m).arr A) :
    (R.taxi _).src.app ((S.horn _).app a) = R.standard.app () ∧
    (R.taxi _).tgt.app ((S.horn _).app a) = R.standard.app () :=
  ⟨(((S.seatMap m).trans (S.steer m).map).src a).trans a.left.property,
    (((S.seatMap m).trans (S.steer m).map).tgt a).trans a.right.property⟩

def tram (m : ℕ∞) : (S.street m).arr ⟶ pi (fun _ : R.I => keyhole R (S.throttle m)) where
  app a i := ⟨((),(S.horn m).app a i), Prod.ext (congrFun (S.horn_ends a).1 i).symm
    (congrFun (S.horn_ends a).2 i).symm⟩
  naturality φ a := funext fun i =>
    Subtype.ext (Prod.ext rfl (congrFun ((S.horn m).naturality φ a) i))

lemma tram_pb (m : ℕ∞) : IsPullback (S.tram m) (S.street m).src (toPt _) (toPt _) := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A a b e h
    exact S.street_ext h (congrArg (fun z i => (z i).val.2) e)
  · intro A k x _
    let a : (R.taxi (S.throttle m)).arr A := fun i => (k i).val.2
    have src : (R.taxi _).src.app a = R.standard.app () :=
      funext fun i => congrArg Prod.fst (k i).property.symm
    have tgt : (R.taxi _).tgt.app a = R.standard.app () :=
      funext fun i => congrArg Prod.snd (k i).property.symm
    let b : (S.traffic m).arr A := ⟨(a, (S.seat m).app x), src.trans x.property.symm⟩
    let y : S.trim m A :=
      ⟨((S.traffic m).tgt.app b,()), ((S.steer m).map.tgt b).symm.trans tgt⟩
    exact ⟨⟨x,y,b,rfl,rfl⟩, funext fun _ => Subtype.ext (Prod.ext rfl rfl),rfl⟩

variable [JetDigitIso R.p R.k R.n R.E]

lemma keyhole_tt (n : ℕ) : Nonempty (keyhole R n ≅ R.tt n) := by
  let u := latSpace.stdHom R.p R.k R.n R.E ≫ (R.turn n).id
  have s : u ≫ (R.turn n).src = latSpace.stdHom .. := by ext1 A x; exact (R.turn n).src_id _
  have t : u ≫ (R.turn n).tgt = latSpace.stdHom .. := by ext1 A x; exact (R.turn n).tgt_id _
  let P : isoBundle.Pen n (latSpace.stdHom R.p R.k R.n R.E) (latSpace.stdHom ..) :=
    ⟨u,u,s,t,s,t⟩
  have := JetDigitIso.isIso P
  exact ⟨(asIso P.chart).symm ≪≫ ⟨prod.snd,prod.lift (toPt _) (𝟙 _), rfl, rfl⟩⟩

variable [ChartedAPI R.k] [CourtyardAPI R.k]

lemma tram_clear (m : ℕ) {X Y : Space R.k} {f : X ⟶ (S.street m).arr}
    {p : X ⟶ Y} {g : Y ⟶ S.trim m} (s : IsPullback f p (S.street m).src g) (cy : Charted Y) :
    Charted X ∧ Breeze p := by
  have sq := s.paste_horiz (S.tram_pb _)
  let n := m + S.buffer
  have e : S.throttle m = (n:ℕ∞) := by simp [n,throttle]
  obtain ⟨h⟩ : Nonempty (keyhole R (S.throttle m) ≅ R.tt n) := e.symm ▸ keyhole_tt n
  let u := Space.pi.map (fun _ : R.I => h.hom) ≫ inv (R.feed n)
  have : IsIso (Space.pi.map (fun _ : R.I => h.hom)) :=
    ⟨Space.pi.map (fun _ => h.inv),
      by ext1 A x; exact funext fun i => congrArg (·.app (x i)) h.hom_inv_id,
      by ext1 A x; exact funext fun i => congrArg (·.app (x i)) h.inv_hom_id⟩
  have a := (OpenImm.of_isIso u).comp ((R.dial_open n).comp (OpenImm.of_isIso (R.meadowPerf _)))
  let z : perfection R.p (R.unitFlat (R.Dial n)) ⟶ pt R.k ×ₛ _ := prod.lift (toPt _) (𝟙 _)
  have : IsIso z := ⟨prod.snd, rfl, rfl⟩
  have b := open_plot_base sq (r:=u ≫ R.dial n ≫ R.meadowPerf _) (a.comp (OpenImm.of_isIso z))
  exact ⟨(cy.prod (tent_pqp _).charted).openImm b,
    (Breeze.of_openImm b).comp (.perfect_affine ..)⟩

lemma street_fresh (m : ℕ) : (S.street m).Fresh where
  base s cy :=
    let h := S.tram_clear m s cy
    ⟨h.1,h.2.isOpenMap⟩
  fiber s cy := (S.tram_clear m s cy).2.fiber

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
