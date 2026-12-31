module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tether
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Billow
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Pose

/-! # Buttons in billow coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

namespace Ground

variable (G : Ground) {ι : Type}

def ray {A} (z : G.meadow ι A) (i : ι) : A := core.proj G.p A (z i)

lemma ray_map {A B} (f : A ⟶ B) (z : G.meadow ι A) (i : ι) :
    G.ray ((G.meadow ι).map f z) i = f (G.ray z i) :=
  ConcreteCategory.congr_hom (core.map_proj _ f) _

lemma ray_zero {A} (i : ι) : G.ray (A := A) (fun _ => 0) i = 0 :=
  map_zero (core.proj G.p A).hom

lemma ray_bijective {A : G.Alg} [PerfectRing A G.p] :
    Function.Bijective (G.ray (ι := ι) (A := A)) :=
  let h : Function.Bijective (fun x : G.Coord A => core.proj _ _ x) :=
    (((CategoryTheory.forget (CommAlgCat G.k)).mapIso (asIso (core.proj G.p A))).toEquiv).bijective
  ⟨fun _ _ e => funext fun i => h.1 (congrFun e i),
    fun f => ⟨(fun i => (h.2 (f i)).choose),funext fun i => (h.2 (f i)).choose_spec⟩⟩

end Ground

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
    {l : ℕ}

open Shape


lemma rise_full_ray {A} (z : R.meadow S.Rung A) :
    S.full ((S.reedRise ⊤).app z) = rise (R.ray z) := by
  change Matrices.map _ (Matrices.map _ (rise z)) = _
  erw [← Matrices.map_comp,show (R.unjet A).comp JetRing.of = _ from
    RingHom.ext (R.unjet_of ·), map_rise]
  rfl

def Pilot.castLow (p : Pilot S F) (m : ℕ∞) : S.atlas m F.ring :=
  (S.forget le_top).app p.data

lemma Scene.Framed.draft (x : C.Framed) {z : S.Rung → unitBall F.K}
    (hz : ∀ i, ‖z i‖ < 1)
    {w : R.meadow S.Rung F.ring} (hw : R.ray w = z) :
    (x.button z).pilot.castLow l = updraft (x.pilot.castLow l) w := by
  let : Group (S.atlas ⊤ F.ring) := inferInstanceAs (Group (S.Matrices _))
  have e : (x.button z).pilot.data =
      x.pilot.data * (S.reedRise ⊤).app w := by
    apply S.full_bijective.1
    rw [pilot_full]

    have fm (a b : S.atlas ⊤ F.ring) : S.full (a*b) = S.full a * S.full b :=
      map_mul (Matrices.map _) _ _
    rw [fm,
      pilot_full,rise_full_ray,hw]
    obtain ⟨t,ht,_,b⟩ := Sampling.World.btn_small hz zero_lt_one
    exact (Scene.Tune.ofFramed x).button_data (.const ht) b
  rw [Pilot.castLow, e]
  let : Group (S.atlas l F.ring) := inferInstanceAs (Group (S.Matrices _))
  let f := (S.forget (show (l:ℕ∞) ≤ ⊤ from le_top)).app (A := F.ring)
  have fm a b : f (a*b) = f a * f b := map_mul (Matrices.map _) _ _
  refine (fm _ _).trans (congrArg (f _ * ·) ?_)
  change Matrices.map _ (Matrices.map _ _) = Matrices.map _ _
  rw [← Matrices.map_comp]
  exact congrArg (fun f => Matrices.map f _) (RingHom.ext fun _ => JetRing.lower_of le_top _)


end OAI.NumberTheory.Langlands.LatticeModifications.Wall
