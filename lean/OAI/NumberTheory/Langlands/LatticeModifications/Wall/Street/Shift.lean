module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Key
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate

/-!
# Equivariance of the activation jet
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

variable {k l : ℕ∞} {A B : R.Alg}

def castOff (h : k ≤ l) : R.Jet l A →+* JetRing R.p k A :=
  (JetRing.map (core.proj R.p A).hom.toRingHom).comp (JetRing.lower h)

lemma castOff_lower (h : k ≤ l) :
    (castOff h).comp (JetRing.lower le_top) =
      JetRing.of.comp (R.unjet A) := by
  apply RingHom.ext
  intro x
  obtain ⟨x,rfl⟩ := JetRing.of_surjective x
  simp [castOff,Ground.unjet_of]

lemma castOff_map (h : k ≤ l) (f : A ⟶ B) :
    (castOff h).comp (R.jetMap l f) =
      (JetRing.map f.hom.toRingHom).comp (castOff h) := by
  simp only [castOff,RingHom.comp_assoc, Ground.lower_map]
  rw [← RingHom.comp_assoc, ← RingHom.comp_assoc]
  congr 1
  rw [Ground.jetMap, ← JetRing.map_comp, ← JetRing.map_comp]
  exact congrArg (fun f ↦ JetRing.map (p := R.p) (l := k) f.hom.toRingHom) (core.map_proj R.p f)

def post (i : R.I) (h : k ≤ l) (a : S.Actor l A) : Door R k A :=
  Gauge.map (castOff h) (a i).2

lemma post_map (i : R.I) (h : k ≤ l) (a : S.Actor l A) (f : A ⟶ B) :
    post i h (Actor.map f a) = (Door ..).map f (post i h a) :=
  congrArg (fun g => Gauge.map g (a i).2) (castOff_map h f)

lemma post_lower (i : R.I) (h : k ≤ l) (a : S.Actor ⊤ A) :
    post i h (Actor.lower le_top a) =
      Gauge.trunc k (Gauge.map (R.unjet A) (a i).2) :=
  congrArg (fun g => Gauge.map g (a i).2) (castOff_lower h)

variable {X : Space R.k}
 {i : R.I} {D : Setting R} {O : Layer S} {r : Reading D O} {aim : D.Stone → R.JAll}
 {p p' : X ⟶ O.sp} {g g' : X ⟶ Door R k}

lemma Echo.act_home (hg : Echo i r aim p g) (hg' : Echo i r aim p' g')
    (hl : Lit r p) (pos : 0 < (O.level : ℕ∞)) (h : k ≤ O.level)
    (x : X R.home) (a : S.Actor O.level R.home) (ha : a.Fits 0)
    (e : O.spAct.act a (p.app x) ha = p'.app x) :
    g'.app x * post i h a = g.app x := by
  obtain ⟨a,ha₁,rfl⟩ := liftActor pos le_top ha
  obtain ⟨b,d,w,e₁⟩ := hl x
  obtain ⟨u,hu,eu⟩ := hg x b d w e₁
  have e₂ : r.pick (b.act a ha₁).inspector d = p'.app x := by
    rw [Badge.act_inspector, ← r.reframe, e₁]; exact e
  obtain ⟨v,hv,ev⟩ := hg' x (b.act a ha₁) d ((Badge.act_white ..).mpr w) e₂
  let c := Gauge.map (R.unjet R.home) (a i).2
  have vu : v * c = u := by
    apply Gauge.laurent_injective
    rw [map_mul,hv,hu, ← Badge.act_smul, Badge.act_g]
    rw [show Gauge.laurent c = Actor.close i a from rfl]
    exact inv_mul_cancel_right _ _
  rw [← eu, ← ev, post_lower, ← vu]
  exact (map_mul ..).symm

lemma Echo.act [ChartedAPI R.k] (hg : Echo i r aim p g) (hg' : Echo i r aim p' g')
    (hx : Charted X) (hl : Lit r p) (pos : 0 < (O.level : ℕ∞)) (h : k ≤ O.level)
    (a : ∀ {A}, X A → S.Actor O.level A) (ha : ∀ {A} (x : X A), (a x).Fits 0)
    (nat : ∀ {A B} (f : A ⟶ B) (x : X A), Actor.map f (a x) = a (X.map f x))
    (e : ∀ {A} (x : X A), O.spAct.act (a x) (p.app x) (ha x) = p'.app x)
    (x : X A) :
    g'.app x * post i h (a x) = g.app x := by
  let L : X ⟶ Door R k :=
    { app y := g'.app y * post i h (a y)
      naturality f y := by rw [Gr.base_mul, ← post_map, nat,g'.naturality] }
  have E : L = g := ext_home hx (door_sep ..)
    (fun y => hg.act_home hg' hl pos h y (a y) (ha y) (e y))
  exact congrArg (·.app x) E

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
