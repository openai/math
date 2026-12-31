module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas
public import OAI.NumberTheory.Langlands.Witt.Laurent

/-!
# Full marks

In matrix coordinates a marking at a slot of the infinite-level atlas
is a solution in rational Witt vectors of the closing equation. If a is a
change of frame with final change c, the marked frame g becomes
g c⁻¹; a change of marking j acts by left multiplication j g.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape _root_.OAI.NumberTheory.Langlands.Witt Profile

namespace Ground

variable (G : Ground)

abbrev RatGauge (A : G.Alg) := Gauge G.n G.E (Laurent G.p A)

variable {A B C : G.Alg}

def ratMap (f : A ⟶ B) : G.RatGauge A →* G.RatGauge B :=
  Gauge.map (Laurent.map f.hom.toRingHom)

@[simp] lemma ratMap_id (x : G.RatGauge A) : G.ratMap (𝟙 A) x = x := by
  change Gauge.map (Laurent.map (RingHom.id A)) x = x
  rw [Laurent.map_id]; rfl

lemma ratMap_comp (f : A ⟶ B) (g : B ⟶ C) (x) :
    G.ratMap (f ≫ g) x = G.ratMap g (G.ratMap f x) :=
  congrArg (fun z => Gauge.map z x) (Laurent.map_comp _ _)

def ratF (A : G.Alg) : G.RatGauge A →* G.RatGauge A :=
  Gauge.shiftMap G.σ (Laurent.map (pfrob _ G.p))


lemma ratMap_F (f : A ⟶ B) (x) : G.ratMap f (G.ratF A x) = G.ratF B (G.ratMap f x) := by
  refine congrArg (fun z => Gauge.shiftMap G.σ z x)
    (show (Laurent.map f.hom.toRingHom).comp (Laurent.map (pfrob _ G.p)) =
      (Laurent.map (pfrob _ G.p)).comp (Laurent.map f.hom.toRingHom) from ?_)
  rw [← Laurent.map_comp, ← Laurent.map_comp]
  congr 1
  exact RingHom.ext fun _ => map_pow f.hom _ _

def unjet (A : G.Alg) : G.Jet ⊤ A →+* WittVector G.p A :=
  (WittVector.map (core.proj G.p A).hom.toRingHom).comp
    JetRing.topEquiv.symm.toRingHom

lemma unjet_of (x : WittVector G.p (G.Coord A)) :
    G.unjet A (JetRing.of x) = WittVector.map (core.proj G.p A).hom.toRingHom x :=
  congrArg (WittVector.map (core.proj G.p A).hom.toRingHom) (JetRing.topEquiv.symm_apply_apply x)

lemma map_unjet (f : A ⟶ B) (x) :
    WittVector.map f.hom.toRingHom (G.unjet A x) = G.unjet B (G.jetMap ⊤ f x) := by
  obtain ⟨x, rfl⟩ := JetRing.of_surjective x
  rw [jetMap, JetRing.map_of, unjet_of, unjet_of]
  ext i
  simp only [WittVector.map_coeff]
  exact congrArg (fun z : G.Coord A ⟶ B => z (x.coeff i)) (core.map_proj G.p f).symm


lemma unjet_twist (x : G.Jet ⊤ A) :
    G.unjet A (G.twist ⊤ A x) = WittVector.map (pfrob _ G.p) (G.unjet A x) := by
  obtain ⟨x, rfl⟩ := JetRing.of_surjective x
  rw [twist, JetRing.map_of, unjet_of, unjet_of]
  ext i
  simp only [WittVector.map_coeff]
  exact map_pow (core.proj G.p A).hom (x.coeff i) _

def jetRat (A : G.Alg) : G.Jet ⊤ A →+* Laurent G.p A :=
  Laurent.of.comp (G.unjet A)

lemma map_jetRat (f : A ⟶ B) :
    (Laurent.map f.hom.toRingHom).comp (G.jetRat A) =
      (G.jetRat B).comp (G.jetMap ⊤ f) := by
  apply RingHom.ext; intro x
  simp only [jetRat, RingHom.comp_apply, Laurent.map_of, map_unjet]

lemma jetRat_twist (A : G.Alg) :
    (G.jetRat A).comp (G.twist ⊤ A) =
      (Laurent.map (pfrob _ G.p)).comp (G.jetRat A) := by
  apply RingHom.ext; intro x
  simp only [jetRat, RingHom.comp_apply, Laurent.map_of, unjet_twist]

@[simp] lemma jetRat_tag_zero :
    G.jetRat A (G.tag ⊤ (0 : G.Coord A)) = G.p := by simp [tag]

end Ground


namespace Shape

variable {R : Roster} (S : Shape R) {A B : R.Alg}

/-- Product of all moves and the final matrix, in one slot. -/
def trip (x : S.atlas ⊤ A) (i : R.I) : R.RatGauge A :=
  (VertexData.map (R.jetRat A) (x i)).trip (fun _ => Laurent.pu ..)

lemma map_trip (f : A ⟶ B) (x : S.atlas ⊤ A) (i : R.I) :
    R.ratMap f (S.trip x i) = S.trip ((S.atlas ⊤).map f x) i := by
  have e : Units.map (Laurent.map (p := R.p) f.hom.toRingHom).toMonoidHom
      (Laurent.pu ..) = Laurent.pu .. :=
    Units.ext (map_natCast (Laurent.map f.hom.toRingHom) R.p)
  rw [Ground.ratMap, trip, VertexData.map_trip, trip]
  congr 1
  · exact congrArg (fun z => VertexData.map z (x i)) (R.map_jetRat f)
  · exact funext fun _ => e

namespace Actor

variable {S}

/-- The final change (in the actor). -/
def close (i : R.I) : S.Actor ⊤ A →* R.RatGauge A where
  toFun a := Gauge.map (R.jetRat A) (a i).2
  map_one' := map_one _
  map_mul' _ _ := map_mul ..

lemma map_close (f : A ⟶ B) (a : S.Actor ⊤ A) (i) :
    R.ratMap f (close i a) = close i (Actor.map f a) :=
  congrArg (fun z => Gauge.map z (a i).2) (R.map_jetRat f)


private lemma map_trip_act {n : ℕ} {E : Type} {P : Profile n E}
    {U V : Type} [CommRing U] [CommRing V] (f : U →+* V) (t : P.Panel → U)
    (z : P.Panel → Vˣ) (e : ∀ j, f (t j) = (z j).val)
    (F : Gauge n E U →* Gauge n E U)
    (F' : Gauge n E V →* Gauge n E V)
    (hF : ∀ g, Gauge.map f (F g) = F' (Gauge.map f g))
    (a : P.Actors t) (x) :
    (VertexData.map f (a.act F x)).trip z * Gauge.map f a.close =
      F' (Gauge.map f a.close) * (VertexData.map f x).trip z := by
  rw [Actors.map_act F f e F' hF]
  exact Actors.trip_act F' z (fun _ => rfl) (Actors.map f e a) _

lemma Fits.trip_act {a : S.Actor ⊤ A} (ha : a.Fits 0) (x : S.atlas ⊤ A) (i) :
    S.trip (ha.act x) i * close i a = R.ratF A (close i a) * S.trip x i := by
  let ai := Changes.Fit.actor ha i
  have e : ∀ j, R.jetRat A (S.tags ⊤ 0 ⟨i,j⟩) = (R.p : Laurent R.p A) :=
    fun _ => R.jetRat_tag_zero
  have hF : ∀ g, Gauge.map (R.jetRat A) (twist R ⊤ A g) =
      R.ratF A (Gauge.map (R.jetRat A) g) :=
    fun g => congrArg (fun z => Gauge.shiftMap R.σ z g) (R.jetRat_twist A)
  exact map_trip_act (R.jetRat A) _ (fun _ => Laurent.pu ..) e _ _ hF ai (x i)

end Actor


def Mark (x : S.atlas ⊤ A) (i : R.I) (g : R.RatGauge A) : Prop :=
  g = R.ratF A g * S.trip x i

def Markable (x : S.atlas ⊤ A) (i : R.I) : Prop :=
  ∃ g, S.Mark x i g

variable {S} {x : S.atlas ⊤ A} {i : R.I} {g : R.RatGauge A}

lemma Mark.map (hg : S.Mark x i g) (f : A ⟶ B) :
    S.Mark ((S.atlas ⊤).map f x) i (R.ratMap f g) := by
  rw [Mark, ← map_trip, ← R.ratMap_F, ← map_mul]
  exact congrArg _ hg

lemma Markable.map (h : S.Markable x i) (f : A ⟶ B) :
    S.Markable ((S.atlas ⊤).map f x) i :=
  ⟨_, h.choose_spec.map f⟩

lemma mark_change {a : S.Actor ⊤ A} (ha : a.Fits 0) :
    S.Mark (ha.act x) i g ↔ S.Mark x i (g * Actor.close i a) := by
  unfold Mark
  rw [map_mul, mul_assoc, ← ha.trip_act, ← mul_assoc, mul_left_inj]

lemma Mark.act {a : S.Actor ⊤ A} (hg : S.Mark x i g) (ha : a.Fits 0) :
    S.Mark (ha.act x) i (g * (Actor.close i a)⁻¹) := by
  rwa [mark_change, inv_mul_cancel_right]

lemma markable_act {a : S.Actor ⊤ A} (ha : a.Fits 0) :
    S.Markable (ha.act x) i ↔ S.Markable x i :=
  ⟨fun h => ⟨_, (mark_change ha).mp h.choose_spec⟩, fun h => ⟨_, h.choose_spec.act ha⟩⟩

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
