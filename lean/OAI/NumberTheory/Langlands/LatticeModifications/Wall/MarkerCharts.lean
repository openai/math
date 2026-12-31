module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MarkerChart
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard

/-!
# Marker charts cover; observations on them cover actual loci
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Filter Rain

set_option autoImplicit false

variable {R : Roster} {S : Shape R} {D : Setting R}
variable {B : Set R.I} {a : ℕ} {q : Eon}
variable {A C : R.Alg}

variable [PerfectRing A R.p]

namespace Shape

private def total (x : S.atlas ⊤ A) (j : R.I) : Prop :=
  ∀ {C : R.Alg} (_ : PerfectRing C R.p) (φ : A ⟶ C),
    (∀ (P : Prism R.k) (g : C ⟶ P.R),
      j ∈ rainBasic P ((S.atlas ⊤).map g ((S.atlas ⊤).map φ x))) →
    S.Markable ((S.atlas ⊤).map φ x) j

omit [PerfectRing A R.p] in
private lemma total_of {x : S.atlas ⊤ A} {j : R.I} (m : Marker (S.fileSlot x j)) :
    total x j := by
  intro C _ φ p
  have k (t) : point (S.fileSlot ((S.atlas ⊤).map φ x) j) t ∈
      uAtlas.basic R.p R.k R.σ _ ⊤ := by
    obtain ⟨P,g,rfl⟩ := Prism.of_prime t
    obtain ⟨Q,f,h⟩ := p P g
    rw [show P.star = primeMap f Q.star from Subsingleton.elim ..,
      ← point_map, ← point_map, fileSlot, ← Space.Hom.naturality, ← Space.Hom.naturality]
    exact S.basic_of_markable _ _ h _
  rw [fileSlot,Space.Hom.naturality] at k
  obtain ⟨_,h,-⟩ := S.exists_ticket ((S.atlas ⊤).map φ x) j (m.pick φ k)
    (by rw [m.atlas_pick]; exact (Space.Hom.naturality ..).symm)
  exact ⟨_,h⟩

lemma comprehensive_cover [LocalMarkerAPI R.p R.k R.n R.E] (x : S.atlas ⊤ A) :
    WithCover (fun _ _ φ => S.Comprehensive ((S.atlas ⊤).map φ x)) := by
  suffices WithCover (fun _ _ φ => ∀ j, total ((S.atlas ⊤).map φ x) j) by
    obtain ⟨C,r,g,gf,gs,k⟩ := this
    exact ⟨C,r,g,gf,gs,fun r f j => k j r f⟩
  apply cover_many
  · intro C L _ _ f g j h M r δ
    rw [Space.map_comp, ← Space.map_comp _ g δ]
    exact h r _
  · intro C _ f j
    obtain ⟨L,g,r,gf,gs,m⟩ := LocalMarkerAPI.choose (S.fileSlot ((S.atlas ⊤).map f x) j)
    refine ⟨L,r,g,gf,gs,total_of ?_⟩
    rw [Space.map_comp,fileSlot,Space.Hom.naturality]
    exact m.some

omit [PerfectRing A R.p] in
lemma Comprehensive.map {x : S.atlas ⊤ A} (k : S.Comprehensive x) (f : A ⟶ C) :
    S.Comprehensive ((S.atlas ⊤).map f x) := by
  intro _ r δ j
  rw [← Space.map_comp]
  exact k r _ j

end Shape

lemma chart_cover [LocalMarkerAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]
    (h : q.Valid (S.arrow B) a) (z : h.brooch.Z A) :
    Shape.WithCover (fun _ _ φ => ∃ i, MarkerChart h (h.brooch.Z.map φ z) i) := by
  obtain ⟨x,e⟩ := S.climb le_top (h.brooch.f.app z)
  -- Lift all slots comprehensively.
  obtain ⟨L,_,f,ff,fs,w⟩ := Shape.comprehensive_cover x
  obtain ⟨M,_,g,gf,gs,i,ix⟩ := S.inspect ((S.atlas ⊤).map f x)
  rw [← Space.map_comp] at ix
  let d := h.brooch.Z.map (f ≫ g) z
  have lo : (S.forget le_top).app i.x = h.brooch.f.app d := by
    rw [ix,Space.Hom.naturality,e]; exact (Space.Hom.naturality ..).symm
  -- As in Bowstring, also realize the branch markings and splice.
  obtain ⟨N,r,φ,pf,ps,b,s,y⟩ := (S.arrow B).cover_lease h.fits h.sign_safe
    ((S.aim B _).app i.x) d.1.1 ((congrArg (S.aim B _).app lo).trans d.2.symm)
  obtain ⟨a,ax,ab⟩ := Inspector.splice B (i.map φ) b.inspector
    (by rw [Inspector.map_x,Space.Hom.naturality]; exact y.symm)
  refine ⟨N,r,(f ≫ g) ≫ φ,(ff.comp gf).comp pf,(fs.comp gs).comp ps,a,?_⟩
  rw [Space.map_comp]
  refine ⟨?_,?_,b,ab.symm,s⟩
  · rw [ax,Inspector.map_x,Space.Hom.naturality,lo,← Space.Hom.naturality]
  · rw [ax,Inspector.map_x,ix,Space.map_comp]
    exact Shape.Comprehensive.map (w.map g) _

lemma MarkerChart.map {h : q.Valid (S.arrow B) a} {z : h.brooch.Z A} {i}
    (m : MarkerChart h z i) [PerfectRing C R.p] (f : A ⟶ C) :
    MarkerChart h (h.brooch.Z.map f z) (i.map f) := by
  obtain ⟨b,bi,s⟩ := m.retained
  refine ⟨?_,Shape.Comprehensive.map m.comprehensive f,b.map f,?_,s.map f⟩
  · rw [Inspector.map_x,Space.Hom.naturality,m.low,← Space.Hom.naturality]
  · rw [Inspector.aim_map,← bi,Badge.map_inspector]

lemma HighNoon.markerChartLaw (l : HighNoon S)
    [LocalMarkerAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E] :
    MarkerChartLaw S := by
  refine ⟨fun h => chart_cover h, ?_⟩
  intro D O v B a
  filter_upwards [l v B a] with q g h e A _ z i m d P φ y w
  have r : h.brooch.rel P (i.map φ) y.1.2 := w.symm ▸ ⟨(m.map φ).low,(m.map φ).retained⟩
  rw [g h e P y _ r]
  apply exists_congr; intro j
  constructor
  · rintro ⟨k,a⟩
    exact ⟨k,Subtype.ext (Prod.ext
      (a.symm.trans (by rw [← Inspector.map_smul,← Reading.map];rfl)) w)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,by rw [← Inspector.map_smul,← Reading.map];rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
