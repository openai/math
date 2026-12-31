module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Inspection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Slipway

/-!
# Producing full badges for lease points
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

open Langlands

variable {R : Roster} (S : Shape R) {A B : R.Alg} {Y : Space R.k} {f : Y ⟶ S.poles}
    {t m l : ℕ∞} {a : ℕ}

abbrev flag (t m : ℕ∞) (i : R.I) :=
  uBranch R.p R.k R.σ (S.profile i).word t m

def stampsDown (t : ℕ∞) (i : R.I) : S.fullStamp i ⟶ S.flag t ⊤ i :=
  uBranch.lower _ _ _ _ le_top le_rfl

def AllStamp (x : S.plate t ⊤ A) : Prop :=
  ∀ i, ∃ y, (S.stampsDown t i).app y = x.1 i

lemma full_of_allStamp [PerfectRing A R.p]
    (d : S.lease t S.fits_max f A) (h : S.AllStamp d.1.1.1.1) :
    ∃ b : Badge S A, b.Seals d ∧ b.data = d.1.2 := by
  choose y e using h
  let z : S.plate ⊤ ⊤ A := (y,d.1.1.1.1.2)
  have hz : (S.lowerPlate le_top le_top).app z = d.1.1.1.1 :=
    Prod.ext (funext e) rfl
  obtain ⟨b,hb,rfl'⟩ := Badge.exists_steel d.1.2 z (by
    have hd : (S.front ..).app d.1.1.1.1 = _ := d.2
    rwa [← hz, ← Space.comp_app, lowerPlate_front, descendTrim_refl, Category.comp_id] at hd)
  refine ⟨b, ⟨(forget_refl _).trans hb, ?_⟩, hb⟩
  rw [Badge.slip,rfl',hz]

abbrev portFlag (t m : ℕ∞) (f : Y ⟶ S.poles) (i : R.I) :
    S.port t m f ⟶ S.flag t m i :=
  pb.fst .. ≫ S.hallSlot _ i

variable (r : S.PortRange a t m) (hf : S.WithinCores f a)

include hf

lemma portFlag_bound (d : S.port t m f A) (i) :
    (S.coreSub a i).mem ((uBranch.result ..).app ((S.portFlag ..).app d)) := by
  change (S.coreSub a i).mem (((S.result ..).app d.1.1).1 i)
  rw [d.2]
  exact hf d.1.2 i

include r

variable [PerfectRing A R.p]

lemma cover_allStamp [LocalMarkerAPI R.p R.k R.n R.E]
    (d : S.port t ⊤ f A) :
    WithCover (fun _ _ φ => S.AllStamp ((S.plate ..).map φ d.1.1)) := by
  let u (i) := (S.portFlag _ _ f i).app d
  change WithCover (fun _ _ φ => ∀ i, ∃ y,
    (S.stampsDown t i).app y = (S.flag ..).map φ (u i))
  apply cover_many
  · rintro B C _ _ φ g i ⟨y,e⟩
    exact ⟨(S.fullStamp i).map g y, by rw [Hom.naturality,e,Space.map_comp]⟩
  · intro B _ φ i
    have hb := S.portFlag_bound hf ((S.port ..).map φ d) i
    obtain ⟨C,g,_,hg,hg',y,e⟩ :=
      LocalMarkerAPI.lift_full (r.increase le_top i) _ hb
    exact ⟨C,inferInstance,g,hg,hg',y,by rw [Space.map_comp]; exact e⟩

variable [RoadAPI S] [MarkerAPI R.p R.k R.n R.E] {h : S.Fits m l}

lemma cover_badge [LocalMarkerAPI R.p R.k R.n R.E]
    (x : S.atlas ⊤ A) (d : S.lease t h f A)
    (e : (S.forget le_top).app x = d.1.2) :
    WithCover (fun _ _ φ => ∃ b : Badge S _, b.Seals ((S.lease ..).map φ d) ∧
      b.data = (S.atlas ⊤).map φ x) := by
  obtain ⟨d',rfl,rfl⟩ :=
    (S.lease_cart h S.fits_max r hf le_top le_top).exists_app x d e
  obtain ⟨C,_,φ,hφ,hφ',s⟩ := S.cover_allStamp r hf d'.1.1
  obtain ⟨b,hb,hb'⟩ := S.full_of_allStamp ((S.lease ..).map φ d') s
  refine ⟨C,inferInstance,φ,hφ,hφ',b,?_,hb'⟩
  rw [← Hom.naturality]
  exact hb.lower ..

lemma badge_of_all
    (s : ∀ d : S.port t ⊤ f A, S.AllStamp d.1.1)
    (x : S.atlas ⊤ A) (d : S.lease t h f A)
    (e : (S.forget le_top).app x = d.1.2) :
    ∃ b : Badge S A, b.Seals d ∧ b.data = x := by
  obtain ⟨d',rfl,rfl⟩ :=
    (S.lease_cart h S.fits_max r hf le_top le_top).exists_app x d e
  obtain ⟨b,hb,hb'⟩ := S.full_of_allStamp d' (s _)
  exact ⟨b,hb.lower ..,hb'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
