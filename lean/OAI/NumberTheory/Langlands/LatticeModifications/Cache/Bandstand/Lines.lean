module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Pulse
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-!
# Recovering lines over germ fees
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory DG Filter Freight

variable {Z : DGCat.{0}} {s : Scanner Z} {H : Heart}

namespace Bandstand

variable (B : Bandstand s H)

abbrev gaze (s : Scanner Z) := Germs.lift s.high s.read

abbrev song : Germs s.high H.C ⥤ Germs s.high s.L.C.Obj :=
  Germs.post _ (fun _ => B.print)

/-- Refrain in scanned fees. -/
abbrev Line (x : Z.Obj) (r : Germs s.high H.C) :=
  (gaze s).obj x ≅ B.song.obj r

end Bandstand

namespace Bandstand.Line
attribute [local irreducible] DGCat.instCategoryObj

variable {B : Bandstand s H}
variable {x y z : Z.Obj} {r p q : Germs s.high H.C}

def Matches (a : B.Line x r) (b : B.Line y p) (f : x ⟶ y) (g : r ⟶ p) : Prop :=
  (gaze s).map f ≫ b.hom = a.hom ≫ B.song.map g

lemma match_id (a : B.Line x r) : a.Matches a (𝟙 _) (𝟙 _) := by simp [Matches]

variable {a : B.Line x r} {b : B.Line y p} {c : B.Line z q}
variable {f : x ⟶ y} {f' : y ⟶ z} {g : r ⟶ p} {g' : p ⟶ q}

lemma Matches.comp (h : a.Matches b f g) (k : b.Matches c f' g') :
    a.Matches c (f ≫ f') (g ≫ g') := by
  unfold Matches at *
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, k, ← Category.assoc, h,
    Category.assoc]

lemma Matches.isIso (h : a.Matches b f g) [IsIso g] : IsIso f := by
  have : IsIso ((gaze s).map f ≫ b.hom) := by rw [h]; infer_instance
  have := IsIso.of_isIso_comp_right ((gaze s).map f) b.hom
  exact B.good.iso _ <| (Germs.isIso (x := (gaze s).obj x) (y := (gaze s).obj y)
    (fun t => (s.read t).map f)).1 this

lemma Matches.inv {i : x ≅ y} {j : r ≅ p} (h : a.Matches b i.hom j.hom) :
    b.Matches a i.inv j.inv := by
  unfold Matches at *
  rw [← cancel_epi ((gaze s).map i.hom), ← Category.assoc, ← Category.assoc _ b.hom, h,
    Category.assoc]
  simp

lemma warm (a : B.Line x r) : s.Warm x := by
  filter_upwards [Germs.rep_iso a] with t ht
  let i := asIso (Germs.rep a.hom t)
  have hh := B.good.metal.integral.pure_iHeart (B.ink (r.obj t))
  exact ⟨fun _ h => s.L.price.high_iso (hh.1 h) i.symm, s.L.price.low_iso hh.2 i.symm⟩

lemma Matches.eq {f₂ : x ⟶ y} (h : a.Matches b f g) (k : a.Matches b f₂ g) : f = f₂ := by
  have e : (gaze s).map f = (gaze s).map f₂ := (cancel_mono b.hom).1 (Eq.trans h (Eq.symm k))
  exact B.good.faithful a.warm b.warm _ _ <| (Germs.eq (x := (gaze s).obj x) (y := (gaze s).obj y)
    (fun t => (s.read t).map f) (fun t => (s.read t).map f₂)).1 e


lemma matches_iff :
    a.Matches b f g ↔ ∀ᶠ t in s.high,
      (s.read t).map f ≫ Germs.rep b.hom t =
        Germs.rep a.hom t ≫ B.print.map (Germs.rep g t) := by
  rw [Matches, Germs.ext]
  refine eventually_congr ?_
  filter_upwards [Germs.rep_comp ((gaze s).map f) b.hom,
    Germs.rep_comp a.hom (B.song.map g),
    Germs.rep_lift (l := s.high) s.read f, Germs.rep_post (fun _ => B.print) g] with t h k l m
  rw [h,k,l,m]
  rfl

def steps (b : B.Line y p) (i : x ≅ y) : B.Line x p := (gaze s).mapIso i ≪≫ b

lemma match_steps (b : B.Line y p) (i : x ≅ y) :
    (b.steps i).Matches b i.hom (𝟙 _) := by rw [Matches, B.song.map_id, Category.comp_id]; rfl

/-- Fee is reachable. -/
def Catches (a : B.Line x r) (b : B.Line y p) (i : r ≅ p) : Prop :=
  ∃ f : x ≅ y, a.Matches b f.hom i.hom

variable {i : r ≅ p} {j : p ≅ q}

lemma catches_refl (a : B.Line x r) : a.Catches a (Iso.refl _) :=
  ⟨Iso.refl _, a.match_id⟩

lemma Catches.trans (h : a.Catches b i) (k : b.Catches c j) : a.Catches c (i ≪≫ j) :=
  let ⟨f,h⟩ := h
  let ⟨g,k⟩ := k
  ⟨f ≪≫ g,h.comp k⟩

lemma Catches.symm (h : a.Catches b i) : b.Catches a i.symm :=
  let ⟨f,h⟩ := h
  ⟨f.symm,h.inv⟩

lemma catches_iff : a.Catches b i ↔ ∃ f, a.Matches b f i.hom :=
  ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨f,h⟩ => letI := h.isIso; ⟨asIso f,h⟩⟩

lemma catches_steps (b : B.Line y p) (i : x ≅ y) :
    (b.steps i).Catches b (Iso.refl _) :=
  ⟨i,b.match_steps i⟩

lemma Matches.of_square
    {u v : Z.Obj} {a' : B.Line u r} {b' : B.Line v p}
    {m : x ≅ u} {n : y ≅ v}
    (hl : a.Matches a' m.hom (𝟙 _)) (hr : b.Matches b' n.hom (𝟙 _))
    {f' : u ⟶ v} (h : a'.Matches b' f' g)
    (sq : f ≫ n.hom = m.hom ≫ f') :
    a.Matches b f g := by
  have j := (hl.comp h).comp (hr.inv (j := Iso.refl _))
  simpa only [← sq, Category.assoc, Iso.hom_inv_id, Iso.refl_inv,
    Category.id_comp, Category.comp_id] using j



/-- Pegged square from a fee identity. -/
lemma recover
    {x' y' : Z.Obj} {r' p' : Germs s.high H.C}
    {a' : B.Line x' r'} {b' : B.Line y' p'}
    {m : x ≅ x'} {n : y ≅ y'} {u : r ≅ r'} {v : p ≅ p'}
    (hl : a.Matches a' m.hom u.hom) (hr : b.Matches b' n.hom v.hom)
    {P : x' ⟶ x'} {N : x' ⟶ y'} {P' : r' ⟶ r'} {N' : r' ⟶ p'}
    (old : a.Matches b f g) (peg : a'.Matches a' P P') (new_ : a'.Matches b' N N')
    (move : IsIso P' ∧ P' ≫ u.inv ≫ g ≫ v.hom = N') :
    IsIso P ∧ P ≫ m.inv ≫ f ≫ n.hom = N := by
  have := move.1
  refine ⟨peg.isIso, ?_⟩
  have j := peg.comp (hl.inv.comp (old.comp hr))
  rw [move.2] at j
  exact j.eq new_

end Bandstand.Line

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
