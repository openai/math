module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared.Music
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mark
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil

/-!
# Reading an atlas point on the dock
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

namespace Dock

abbrev key (d : Dock R.p A) : R.Jet ⊤ A →+* d.A := d.pay.comp (R.unjet A)

abbrev part (d : Dock R.p A) (i : R.I) (x : S.atlas ⊤ A) : (S.profile i).VertexData d.A :=
  VertexData.map d.key (x i)

lemma part_move {e : Dock R.p B} (f : A ⟶ B) (hf) (x : S.atlas ⊤ A) :
    VertexData.map (d.along e f.hom.toRingHom hf) (d.part i x) =
      e.part i ((S.atlas ⊤).map f x) := by
  have : (d.along e f.hom.toRingHom hf).comp d.key = e.key.comp (R.jetMap ⊤ f) :=
    RingHom.ext fun q => by
      simp only [key, RingHom.comp_apply, along_pay, R.map_unjet]
  unfold part
  rw [← vertex_comp, this]
  rfl

lemma part_special (f : A ⟶ B) (hf) (x : S.atlas ⊤ A) :
    VertexData.map (d.special f.hom.toRingHom hf) (d.part i x) =
      VertexData.map (R.unjet _) (((S.atlas ⊤).map f x) i) :=
  part_move (e := .all _ _) f _ x

lemma key_tag (d : Dock R.p A) (q : R.Coord A) :
    d.key (R.tag ⊤ q) = d.bar (core.proj R.p A q) := by
  simp only [key, Ground.tag, RingHom.comp_apply, Ground.unjet_of]
  rw [map_sub, map_natCast, WittVector.map_teichmuller]; rfl

lemma part_eq {l : ℕ∞} {x y : S.atlas ⊤ A} {D : Type} [CommRing D] (f : d.A →+* D)
    (k : ℕ) (hk : (k : ℕ∞) ≤ l) (hk' : (R.p : D)^k = 0)
    (he : (S.forget (le_top : l ≤ _)).app x = (S.forget le_top).app y) :
    VertexData.map f (d.part i x) = VertexData.map f (d.part i y) := by
  suffices ∃ g : R.Jet l A →+* D, f.comp d.key = g.comp (JetRing.lower (le_top : l ≤ _)) by
    obtain ⟨g,hg⟩ := this
    unfold part
    rw [← vertex_comp, ← vertex_comp, hg, vertex_comp, vertex_comp]
    exact congrArg (VertexData.map g) (congrFun he i)
  let m : R.Jet ⊤ A →+* R.Jet k A := JetRing.lower le_top
  have hs : Function.Surjective m := by
    intro x
    obtain ⟨x,rfl⟩ := JetRing.of_surjective x
    exact ⟨_, JetRing.lower_of _ _⟩
  have hr : RingHom.ker m ≤ RingHom.ker (f.comp d.key) := by
    intro x hx
    obtain ⟨x,rfl⟩ := JetRing.of_surjective x
    rw [RingHom.mem_ker] at hx
    unfold m at hx
    rw [JetRing.lower_of, JetRing.of_eq_zero_iff_dvd] at hx
    have he' := map_dvd ((f.comp d.key).comp JetRing.of) hx
    rw [map_pow, map_natCast, hk', zero_dvd_iff] at he'
    exact he'
  let g := m.liftOfSurjective hs ⟨_,hr⟩
  refine ⟨g.comp (JetRing.lower hk), (RingHom.ext fun x => ?_).symm⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, JetRing.lower_lower]
  exact m.liftOfSurjective_comp_apply hs ⟨_,hr⟩ x

lemma part_precision {l : ℕ∞} {x y : S.atlas ⊤ A} (hk : ((k+k : ℕ) : ℕ∞) ≤ l)
    (he : (S.forget (le_top : l ≤ _)).app x = (S.forget le_top).app y) :
    VertexData.map (d.token (k+k)).pay (d.part i x) =
      VertexData.map (d.token (k+k)).pay (d.part i y) :=
  part_eq _ _ hk (cut_pow _ _) he

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Dock
