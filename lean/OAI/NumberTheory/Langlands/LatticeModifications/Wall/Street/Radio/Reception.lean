module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Airwave
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Horn
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio.Score
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

open _root_.WittVector

namespace Radio

private lemma key (p : (pier (0 : A)).Slip k →+* A)
    (hp : p.comp ((pier 0).print k) = constantCoeff) :
    (p.comp ((pier 0).token k).pay).comp (pier 0).key =
      (R.res₁ A).comp (JetRing.lower le_top) := by
  change (p.comp ((pier 0).print k)).comp _ = _
  rw [hp]
  ext w
  obtain ⟨v,rfl⟩ := JetRing.of_surjective w
  rw [RingHom.comp_apply,R.unjet_of,RingHom.comp_apply,JetRing.lower_of,
    Ground.res₁, RingHom.comp_apply, JetRing.residue_of]
  rfl

variable (ρ : Radio c M u k)

lemma riff_data (q : Airwave c M u x) (le : (1 : ℕ∞) ≤ O.level) :
    (ρ.riff q).x = toneData c ((M.map ≫ O.base ≫ S.forget le).app x) := by
  obtain ⟨p,hp⟩ := ρ.pitch q
  obtain ⟨y,hy⟩ := ρ.medium.sound x
  have := q.perfect
  rw [ρ.riff_eq q p hp,ρ.note_x _ _ hy,Dock.part]
  rw [← Category.assoc,comp_app,← hy,forget_forget]
  exact congrArg (fun f => VertexData.map f (y c.i)) (key p hp)

lemma riff_solo {z : M.space A} {a} (h : M.gd.Edge a x z)
    (q : Airwave c M u x) (r : Airwave c M u z) (le : (1 : ℕ∞) ≤ O.level)
    (b : (S.gd 1).arr A)
    (hx : b.src = (M.map ≫ O.base ≫ S.forget le).app x)
    (hz : (S.gd 1).tgt.app b = (M.map ≫ O.base ≫ S.forget le).app z)
    (ha : b.actor = Actor.lower le a.actor) :
    Solo c b (ρ.riff q) (ρ.riff r) := by
  refine horn _ _ _ (by rw [hx,ρ.riff_data q le]) (by rw [hz,ρ.riff_data r le]) ?_
  rcases h with ⟨rfl,rfl⟩
  obtain ⟨m,hm,eq⟩ := liftActor ρ.medium.lt le_top a.fits
  obtain ⟨p,hp⟩ := ρ.pitch q
  have := q.perfect
  intro j
  let D := pier (0 : A)
  let v := j.val.vertex 0
  let l := S.vertexLead c.i v
  have e : Actors.left (D.pulse R.σ) v (D.bat c.i hm) = Gauge.map D.key (l.act m) := by
    rw [show l.act m = _ from S.vertexLead_act c.i v hm]
    exact (Actors.map_left _ D.key _ _ D.key_pulse _ _).symm
  have g : (S.vertexCoin c.i v j.val.factor).mat b =
      (Mosaic.send (p.comp (D.token k).pay)
        (Actors.left (D.pulse R.σ) v (D.bat c.i hm) j.val.factor)).val := by
    change R.redMat _ (l.act b.actor) = _
    rw [ha,← eq,Actor.lower_lower,← l.lower,e]
    exact congrArg (fun f => (Gauge.map f (l.act m) j.val.factor).val) (key p hp).symm
  rw [ρ.riff_eq q p hp,ρ.riff_eq r p hp,g]
  exact congrArg Units.val ((ρ.act_note (d := D) a hm eq q.divides r.divides p
    (switch_off (d := D) q p hp)).2 j)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio
