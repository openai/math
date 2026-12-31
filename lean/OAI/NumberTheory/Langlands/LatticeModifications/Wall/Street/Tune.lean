module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Sealed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Sink
import OAI.NumberTheory.Langlands.AG.RedCore

/-!
# Sustain the marked gauge across the dock
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Mosaic Polygon Profile
variable {A B : R.Alg} {d : Dock R.p A} {i : R.I} {k : ℕ}
    {a : Mosaic (S.profile i).word}

abbrev Glow (d : Dock R.p A) (k : ℕ) :=
  ∀ {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B), f d.r = 0 → Gauge R.n R.E (JetRing R.p k B)

variable {z : d.A} {x : (S.profile i).VertexData d.A}
    {h : Cleared a z x} {γ : Glow d k}

structure Tune (h : Cleared a z x) (γ : Glow d k) (g : Gauge R.n R.E (d.Slip k)) : Prop where
  root : h.Root k R.σ g
  agrees {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B) (hr : f d.r = 0) :
    Gauge.map (d.exit k f.hom.toRingHom hr) g = γ f hr

lemma Tune.eq [PerfectRing A R.p] {g g'}
    (t : Tune h γ g) (t' : Tune h γ g') : g = g' := by
  obtain ⟨B,_,f,hf⟩ := sink d.r
  exact d.unique k R.σ f.hom.toRingHom hf.vanishes hf.reflect t.root t'.root
    ((t.agrees _ _).trans (t'.agrees _ _).symm)

def Mild (γ : Glow d k) : Prop :=
  ∀ {B C : R.Alg} [PerfectRing B R.p] [PerfectRing C R.p] (f : A ⟶ B)
    (m : B ⟶ C) (hr hr'),
    (Door ..).map m (γ f hr) = γ (f ≫ m) hr'

lemma tune (mild : Mild γ) [PerfectRing A R.p] (hk : 0 < k)
    {t : A} (ht : d.r ∣ t^k) (x : S.atlas ⊤ A)
    (h : Cleared a (d.bar t) (d.part i x))
    (ok : ∀ {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B) (hr : f d.r = 0)
      (c : ClearStd a ((S.atlas ⊤).map f x)),
      flashes R k B (γ f hr) * c.draft k = γ f hr) :
    ∃ g, Tune h γ g := by
  obtain ⟨B,_,f,hf⟩ := sink d.r
  let l := f.hom.toRingHom
  have hr : l d.r = 0 := hf.vanishes
  have := isReduced_of_pfrob_bij R.p B
  have tz : l t = 0 := by
    have e := map_dvd l ht
    rw [hr, map_pow, zero_dvd_iff] at e
    exact IsNilpotent.eq_zero ⟨_,e⟩
  let π := d.special l hr
  have ez := d.special_bar l hr tz
  have ex := d.part_special (i := i) f hr x
  have c : ClearStd a ((S.atlas ⊤).map f x) := by
    unfold ClearStd stdpart
    rw [← ex]
    exact h.move π ez (Dock.reg (.all _ _))
  have draft : Gauge.map (d.exit k l hr) (Gauge.map (d.token k).pay h.tally) = c.draft k := by
    have ef : (d.exit k l hr).comp (d.token k).pay = JetRing.of.comp π :=
      RingHom.ext (d.exit_pay k l hr)
    rw [← Gauge.map_comp_apply, ef, Gauge.map_comp_apply, h.move_tally π c ez ex]
  obtain ⟨g,v,w⟩ := d.solve k R.σ l hr hf.reflect hk hf.surj
    (Gauge.map (d.token k).pay h.tally) (γ f hr) (by rw [draft]; exact ok f hr c)
  refine ⟨g,w,?_⟩
  intro C _ u hu
  obtain ⟨m,rfl⟩ := hf.factor u hu
  have e : (JetRing.map m.hom.toRingHom).comp (d.exit k l hr) =
      d.exit k (f ≫ m).hom.toRingHom hu :=
    RingHom.ext (d.map_exit k l hr m.hom.toRingHom hu)
  rw [← e, Gauge.map_comp_apply, v]
  exact mild f m hr hu

variable {C : Type} [CommRing C]

/-- Stave read over a test ring. -/
def Spark (h : Cleared a z x) (γ : Glow d k) (p : d.Slip k →+* C)
    (s : Stave (S.profile i) a C) : Prop :=
  ∃ g, Tune h γ g ∧ h.music k R.σ g p = s

variable {p : d.Slip k →+* C} {s s' : Stave (S.profile i) a C}

lemma Spark.eq [PerfectRing A R.p] (hs : Spark h γ p s) (hs' : Spark h γ p s') :
    s = s' := by
  obtain ⟨g,t,rfl⟩ := hs
  obtain ⟨g',t',rfl⟩ := hs'
  rw [t.eq t']

lemma Spark.map (hs : Spark h γ p s) {D : Type} [CommRing D] (f : C →+* D) :
    Spark h γ (f.comp p) (Stave.map f s) := by
  obtain ⟨g,t,rfl⟩ := hs
  exact ⟨g,t,(h.map_music ..).symm⟩

lemma Spark.near (hs : Spark h γ p s)
    {x'} (h' : Cleared a z x') (hz : z ∣ (R.p : d.A)^k)
    (hx : VertexData.map (d.token (k+k)).pay x = VertexData.map (d.token (k+k)).pay x') :
    Spark h' γ p s := by
  obtain ⟨g,t,rfl⟩ := hs
  exact ⟨g,⟨(h.near_root _ _ h' hz hx g).mp t.root, t.agrees⟩,(h.near_music _ _ h' hz hx g p).symm⟩

lemma Spark.move (hs : Spark h γ p s) {e : Dock R.p B} {y : e.A}
    {δ : Glow e k}
    {v : (S.profile i).VertexData e.A}
    (h' : Cleared a y v) (f : A ⟶ B) (hf)
    (hz : d.along e f.hom.toRingHom hf z = y)
    (hx : VertexData.map (d.along e f.hom.toRingHom hf) x = v)
    (hg : ∀ {D : R.Alg} [PerfectRing D R.p] (m : B ⟶ D) hm hm',
      γ (f ≫ m) hm = δ m hm')
    (q : e.Slip k →+* C)
    (hp : q.comp (trim R.p k (d.along e f.hom.toRingHom hf)) = p) :
    Spark h' δ q s := by
  subst p
  obtain ⟨g,t,rfl⟩ := hs
  refine ⟨_, ⟨h.move_root _ _ h' _ hf hz hx t.root,?_⟩,(h.move_music _ _ h' _ hf hz hx _ _).symm⟩
  intro D _ m hm
  have hr : (f ≫ m).hom.toRingHom d.r = 0 :=
    zero_dvd_iff.mp ((show m.hom.toRingHom e.r = 0 from hm) ▸ map_dvd m.hom.toRingHom hf)
  have c : (e.exit k m.hom.toRingHom hm).comp (trim R.p k (d.along e f.hom.toRingHom hf)) =
      d.exit k (f ≫ m).hom.toRingHom hr :=
    RingHom.ext (d.exit_along e k f.hom.toRingHom hf m.hom.toRingHom hm hr)
  rw [← Gauge.map_comp_apply, c,t.agrees]
  exact hg ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
