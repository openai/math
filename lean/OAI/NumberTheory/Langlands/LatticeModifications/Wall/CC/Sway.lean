module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Jolt
public import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Shake the graph
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

open scoped Matrix

lemma beacon_gust {l : ℕ∞} (hl : 0 < l) (t : R.Coord A) (a : S.Animator l A) (v) :
    beacon f t (gust hl f t a v) = f.whip hl (f.gnat t) a (beacon f t v) := by
  refine land_ext rfl ?_
  intro i j
  change landCoord _ _ _ = landCoord (landVec _ _) _ _
  rw [landCoord_vec]
  have eq : landCoord (beacon f t v) i = (proj A) ∘ row v i :=
    funext fun _ => landCoord_vec ..
  rw [eq,beacon,landCoord_vec,gust_row]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,lag,map_add,map_mul,map_pow,
    RingHom.map_mulVec]
  rfl

namespace Lake

@[ext]
structure Sway (A : R.Alg) where
  y : Y X A
  e : S.inputs A
  a : S.Animator X.O.level A
  visit : X.P.Visits D.N ((proj X).app y) e a

def sway : Space R.k where
  obj := Sway X
  map φ z := ⟨(Y X).map φ z.y,_,_,z.visit.map φ⟩
  map_id z := Sway.ext ((Y X).map_id _) (S.inputs.map_id z.e) (Animator.map_id z.a)
  map_comp φ ψ z := Sway.ext ((Y X).map_comp φ ψ _) (S.inputs.map_comp φ ψ z.e)
    (Animator.map_comp φ ψ z.a)

def src : sway X ⟶ Y X := ⟨fun z => z.y, fun _ _ => rfl⟩
def jig : sway X ⟶ X.P.rock D.N := ⟨fun z => ⟨_,_,_,z.visit⟩, fun _ _ => rfl⟩

lemma jig_sq : IsPullback (jig X) (src X) (X.P.root D.N) (proj X) := by
  refine isPullback_of_app rfl ?_ ?_
  · exact fun _ _ _ e h => Sway.ext h (congrArg Needle.Jolt.e e) (congrArg Needle.Jolt.a e)
  · rintro A ⟨x,e,a,v⟩ y eq
    change x = _ at eq
    subst x
    exact ⟨⟨y,_,_,v⟩,rfl,rfl⟩

def tail : sway X ⟶ R.meadow S.Rung where
  app z := gust X.pos f ((time X).app z.y) z.a ((vec X).app z.y)
  naturality φ z := by
    erw [gust_map]
    change gust _ _ ((time X).app ((Y X).map φ z.y)) _ _ = _
    rw [(time X).naturality]; rfl

variable {X} (k : X.P.Shake D.N)

def blow : sway X ⟶ air X :=
  prod.lift (jig X ≫ k.dest) (tail X)

lemma blow_blue (w : Calm X) [PerfectRing A R.p] (z : sway X A)
    (h : ∀ q, point z.y q ∈ blue X) :
    (lake X).mem ((blow k).app z) := by
  have e : temp X ((jig X ≫ k.dest).app z) = temp X ((proj X).app z.y) :=
    k.dest_t ((jig X).app z)
  have u := blue_point.mp h
  refine (w.marker _ (e.symm ▸ u) _).mpr ?_
  rw [e]
  change f.Represents (beacon _ _ (gust _ _ _ _ _)) _
  erw [beacon_gust]
  exact k.aero _ _ _ z.visit ((w.marker _ u _).mp z.y.property)

structure Bridge (X : D.PeakBody f) where
  calm : Calm X
  k : X.P.Shake D.N
  smooth : Charted (sway X)
  preserves {A : _} (z : sway X A) : (lake X).mem ((blow k).app z)

def bridge [ChartedAPI R.k] [RockAPI S] (w : Calm X) : Bridge X where
  calm := w
  k := k
  smooth := ((RockAPI.rocking ..).open_map (jig_sq X) w.charted).1
  preserves {A} z := by
    obtain ⟨c,o⟩ := (RockAPI.rocking ..).open_map (jig_sq X) w.charted
    have g : ptMap (src X) ⁻¹' blue X ⊆ ptMap (blow k) ⁻¹' Set.range (ptMap (incl X)) := by
      intro p
      induction p using byPerfect (R:=R) with
      | _ x p hp =>
        intro h
        exact ⟨point ⟨_,blow_blue k w x (fun q => hp q ▸ h)⟩ p,rfl⟩
    obtain ⟨l,e⟩ := w.closed.exists_lift_of_dense c.reduced (blow k)
      ((w.dense.preimage o).mono g)
    rw [← e]
    exact (l.app z).property

def Bridge.tgt (b : Bridge X) : sway X ⟶ Y X :=
  (lake X).lift _ b.preserves

lemma Bridge.time_tgt (b : Bridge X) (z : sway X A) :
    (time X).app (b.tgt.app z) = (time X).app z.y :=
  b.k.dest_t ((jig X).app z)

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
