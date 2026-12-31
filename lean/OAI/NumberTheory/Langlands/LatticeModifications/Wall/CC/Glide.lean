module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Ice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Perch
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-!
# Peak graph realizes the readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

section
variable {k : Type} [Field k] {V W : Space k} {i : V ⟶ W} {J H L : CommAlgCat k}

lemma liftInj (hi : ClosedImm i) (φ : J ⟶ H) (inj : Function.Injective φ) (x : W J)
    (h : ∃ y, i.app y = W.map φ x) : ∃ y, i.app y = x := by
  obtain ⟨I,e⟩ := hi.exists_ideal
  rw [e.mem] at h ⊢
  rw [I.naturality] at h
  refine bot_unique (fun a m => inj ?_)
  have hz : φ a = 0 := h.le (Ideal.mem_map_of_mem _ m)
  rw [hz]
  exact φ.hom.map_zero.symm

lemma sepInj (h : Separated V.toPt) (φ : J ⟶ H) (inj : Function.Injective φ)
    {x y : V J} (e : V.map φ x = V.map φ y) : x = y := by
  obtain ⟨z,g⟩ := liftInj h.diagonal φ inj ⟨(x,y),rfl⟩
    ⟨V.map φ x,Subtype.ext (Prod.ext rfl e)⟩
  have w := congrArg Subtype.val g
  have l := congrArg Prod.fst w
  have r := congrArg Prod.snd w
  exact l.symm.trans r

open IsLocalRing

lemma liftTwo [IsLocalRing J] (hi : Immersion i) (φ : J ⟶ H) (inj : Function.Injective φ)
    (ψ : J ⟶ L) (p : PrimeSpectrum L) (hp : primeMap ψ p = closedPoint J)
    (x : W J) (a : ∃ y, i.app y = W.map φ x) (b : ∃ y, i.app y = W.map ψ x) :
    ∃ y, i.app y = x := by
  obtain ⟨_,c,o,hc,ho,rfl⟩ := hi
  obtain ⟨z,rfl⟩ := ho.exists_lift_localRing x (by
    obtain ⟨y,e⟩ := b
    rw [← hp,← point_map,← e]
    exact ⟨point (c.app y) p,rfl⟩)
  have := ho.mono
  obtain ⟨w,rfl⟩ := liftInj hc φ inj z (by
    obtain ⟨y,e⟩ := a
    exact ⟨y,app_injective o (e.trans (o.naturality φ z).symm)⟩)
  exact ⟨_,rfl⟩

end

lemma home_red :
    primeMap F.red (⊥ : PrimeSpectrum R.k) = IsLocalRing.closedPoint F.ring := by
  have h : Function.Surjective F.red.hom.toRingHom := fun x =>
    ⟨algebraMap R.k _ x,(F.red.hom.commutes x)⟩
  apply PrimeSpectrum.ext
  exact IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective F.red.hom.toRingHom h)

lemma sameTwo {V : Space R.k} (hc : Charted V) {x y : V F.ring}
    (g : V.map (env F).ι x = V.map (env F).ι y)
    (s : V.map F.red x = V.map F.red y) : x = y := by
  obtain ⟨z,e⟩ := liftTwo hc.diagonal (env F).ι (env F).inj F.red _ home_red ⟨(x,y),rfl⟩
    ⟨_,Subtype.ext (Prod.ext rfl g)⟩ ⟨_,Subtype.ext (Prod.ext rfl s)⟩
  have w := congrArg Subtype.val e
  have l := congrArg Prod.fst w
  have r := congrArg Prod.snd w
  exact l.symm.trans r

lemma env_unit (x : F.ring) (hx : x ≠ 0) : IsUnit ((env F).ι x) :=
  isUnit_iff_ne_zero.mpr (fun e => hx ((env F).inj (e.trans (env F).ι.hom.map_zero.symm)))

lemma arrives_same {O : Layer S} (v : O.Valid) {D : Setting R} {r : Reading D O}
    {t : unitBall F.K} (ht : t ≠ 0) {p d x y}
    (hx : r.Arrived t p d x) (hy : r.Arrived t p d y) : x = y := by
  refine sameTwo v.charted (v.iso.unique_app ?_ ?_) (hx.pick.trans hy.pick.symm)
  · intro q
    refine (generic_point (O.t.app _) q).mpr fun m => q.isPrime.ne_top
      (q.asIdeal.eq_top_of_isUnit_mem m ?_)
    erw [O.t.naturality,proj_map,hx.param]
    exact env_unit t ht
  erw [O.forget.naturality,O.forget.naturality]
  exact congrArg _ (Prod.ext (proj_inj (A:=F.ring) (hx.param.trans hy.param.symm))
    (hx.data.trans hy.data.symm))

namespace Lake.Bridge

variable {X} {e : Season f F}

lemma flies (b : Bridge X) (h : e.Active D.T D.N) {d p} (x : X.P.space F.ring)
    (l : X.r.Arrived e.t p d (X.port.app x))
    (v : F.Vec S.Rung) (u : Vec S F.ring) (hu : ∀ i, CC.proj _ (u i) = v i) :
    (lake X).mem (x,u) ↔ Flew X e d p v x := by
  have t : CC.proj _ (temp X x) = e.t := l.param
  have z : beacon f (temp X x) u = windVec e v := by
    refine congrArg₂ (landVec (A:=F.ring)) ?_ ?_
    · rw [sprout_map,t]
    · exact funext fun _ => funext fun _ => hu _
  have : PerfectRing (env F).K R.p := inferInstanceAs (PerfectRing F.K R.p)
  erw [b.calm.buoy (A:=F.ring) (env F).ι (env F).inj x (by rw [t]; exact env_unit _ h.nonzero),z]
  exact ⟨fun g => ⟨l,g⟩,fun g => g.dir⟩

def perch (b : Bridge X) : Perch X where
  Y := b.deck
  valid := b.valid
  spar := b.spar
  π := Lake.proj X
  over := rfl
  lifts y w a ok := ⟨⟨y,w,a,ok⟩,rfl,rfl,b.k.over _ _ _ ok,rfl⟩
  same L z := b.k.same L _ _ _ z.visit
  graph {F} _ h d p v x := by
    constructor
    · intro hx
      have m := (b.flies h x hx.layer v (F.coord ∘ v) (fun _ => F.proj_coord _)).mpr hx
      exact ⟨⟨_,m⟩,⟨hx.layer,fun _ => F.proj_coord _⟩,rfl⟩
    rintro ⟨y,⟨l,u⟩,rfl⟩
    exact (b.flies h _ l _ _ u).mp y.property

end Lake.Bridge

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
