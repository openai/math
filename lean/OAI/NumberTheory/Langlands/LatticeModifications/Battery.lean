module

public import OAI.NumberTheory.Langlands.LatticeModifications.Receiver
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.AG.SpaceNear
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite

/-! Geometric points and geometry of Frobenius equations. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {t u : ℕ∞} {A B : CommAlgCat.{0} k}


lemma receives_local (c : isoJet p k n E t A) :
    ZLocal A (fun φ => ∃ q, Receives ((isoJet ..).map φ c) q) := by
  refine (ends_zarSurj (l := t) (latSpace.std p n E A, (src ..).app c)).mono ?_
  rintro B φ ⟨q,hq⟩
  exact ⟨q,(congrArg Prod.fst hq).trans (latSpace.map_std φ),
    (congrArg Prod.snd hq).trans ((src ..).naturality φ c).symm⟩

section
variable [IntegralLang p n E] {K : Type} [Field K] [Algebra k K] [IsAlgClosed K]
  [PerfectRing (CommAlgCat.of k K) p] {c : isoJet p k n E t (CommAlgCat.of k K)}

lemma Wired.solution (hw : Wired σ c) (ht : 0 < t) : ∃ j, Fires σ c j := by
  have h := (receives_local c).localRing
  rw [Space.map_id] at h
  obtain ⟨q,hq⟩ := h
  obtain ⟨b,hb⟩ := hq.charge ht hw
  obtain ⟨x,hx⟩ := jetPerf.lang_solution σ ht b
  obtain ⟨j,hj,e⟩ := hq.split ht x
  exact ⟨j,(hb.iff hj e).mpr hx⟩


lemma Fires.lift (hu : 0 < u) (le : u ≤ t) {j} (hj : Fires σ ((isoJet.lower le).app c) j) :
    ∃ j', Fires σ c j' ∧ (isoJet.lower le).app j' = j := by
  have hw := hj.wired
  rw [Wired,tgt_lower_app,src_lower_app] at hw
  have h := (receives_local c).localRing
  rw [Space.map_id] at h
  obtain ⟨q,hq⟩ := h
  have ht := hu.trans_le le
  obtain ⟨b,hb⟩ := hq.charge ht hw
  obtain ⟨x,e⟩ := (hq.lower le).pref hu hj.toReceives
  obtain ⟨y,hy,rfl⟩ := jetPerf.lang_lift σ hu le b
    (((hb.lower le hu).iff hj.toReceives e).mp hj)
  obtain ⟨j',hj',e'⟩ := hq.split ht y
  exact ⟨j',(hb.iff hj' e').mpr hy,(e'.lower le hu).eq e⟩
end

variable {X Y : Space k}

/-- A space over `X` classifying solutions. -/
structure Battery (σ : Equiv.Perm E) (f : Y ⟶ X)
    (c : X ⟶ isoJet p k n E t) (j : Y ⟶ isoJet p k n E t) : Prop where
  wired ⦃A : _⦄ (x : X A) : Wired σ (c.app x)
  fires ⦃A : _⦄ (y : Y A) : Fires σ (c.app (f.app y)) (j.app y)
  inj ⦃A : _⦄ {y z : Y A} : f.app y = f.app z → j.app y = j.app z → y = z
  surj ⦃A : _⦄ (x : X A) (a) : Fires σ (c.app x) a → ∃ y, f.app y = x ∧ j.app y = a


namespace Battery

variable {f : Y ⟶ X} {c : X ⟶ isoJet p k n E t} {j : Y ⟶ isoJet p k n E t}
  (h : Battery σ f c j)
include h

lemma base {T : Space k} (g : T ⟶ X) :
    Battery σ (pb.snd f g) (g ≫ c) (pb.fst f g ≫ j) where
  wired _ x := h.wired _
  fires _ z := by
    obtain ⟨⟨y,x⟩,e⟩ := z
    change Fires σ (c.app (g.app x)) (j.app y)
    rw [← show f.app y = g.app x from e]
    exact h.fires _
  inj := by
    rintro A ⟨⟨y,x⟩,e⟩ ⟨⟨y',x'⟩,e'⟩ hx hj
    exact Subtype.ext (Prod.ext (h.inj
      (e.trans ((congrArg g.app hx).trans e'.symm)) hj) hx)
  surj _ x a ha := by
    obtain ⟨y,e,e'⟩ := h.surj (g.app x) a ha
    exact ⟨⟨(y,x),e⟩,rfl,e'⟩

lemma lang_pb (ht : 0 < t) (q : X ⟶ isoJet p k n E t)
    (hq : ∀ ⦃A⦄ (x : X A), Receives (c.app x) (q.app x)) :
    ∃ a b, IsPullback a f (jetPerf.lang p k n σ t) b := by
  choose b hb using fun {A} (x : X A) => (hq x).charge ht (h.wired x)
  choose a ha using fun {A} (y : Y A) => (hq _).pref ht (h.fires y).toReceives
  have nb {A B} (φ : A ⟶ B) (x) : b (X.map φ x) = (jetPerf ..).map φ (b x) :=
    (hb _).unique (by rw [Hom.naturality, Hom.naturality]; exact (hb x).map φ)
  have na {A B} (φ : A ⟶ B) (y) : a (Y.map φ y) = (jetPerf ..).map φ (a y) :=
    (ha _).unique (by rw [Hom.naturality, f.naturality, q.naturality]; exact (ha y).map φ)
  refine ⟨⟨a,na⟩,⟨b,nb⟩, isPullback_of_app (Space.hom_ext fun _ y =>
    ((hb _).iff (h.fires y).toReceives (ha y)).mp (h.fires y)) ?_ ?_⟩
  · intro A y z e hx
    change a y = a z at e
    exact h.inj hx ((ha y).eq (by rw [e,hx]; exact ha z))
  · intro A w x e
    obtain ⟨i,hi,ei⟩ := (hq x).split ht w
    obtain ⟨y,rfl,rfl⟩ := h.surj x i (((hb x).iff hi ei).mpr e)
    exact ⟨y,(ha y).unique ei,rfl⟩

lemma prop (ht : 0 < t) (hz : RelZariski f) (P : MorProp k) [TargetLocal P] [BaseStable P]
    (g : P (jetPerf.lang p k n σ t)) : P f := by
  refine TargetLocal.mk_local hz (fun {_} y => (receives_local (c.app y)).mono ?_)
  rintro B φ ⟨q,hq⟩
  obtain ⟨_,_,sq⟩ := (h.base (ofPoint (X.map φ y))).lang_pb ht (ofPoint q)
    (fun {D} ψ => by
      rw [Space.comp_app]
      change Receives (c.app (X.map ψ _)) _
      erw [Hom.naturality, Hom.naturality]
      exact hq.map ψ)
  exact BaseStable.base (P := P) g sq

end Battery

lemma Battery.geo [LangAPI k] [TargetLocal (k := k) FiniteMap] {t : ℕ}
    {f : Y ⟶ X} {c : X ⟶ isoJet p k n E t} {j : Y ⟶ isoJet p k n E t}
    (h : Battery σ f c j) (ht : 0 < (t : ℕ∞)) (hz : RelZariski f) :
    FiniteMap f ∧ Etale f :=
  ⟨h.prop ht hz _ (jetPerf.lang_geo ..).1,h.prop ht hz _ (jetPerf.lang_geo ..).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet

