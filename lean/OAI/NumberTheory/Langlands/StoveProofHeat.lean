module

public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.TriCat.StableImage
public import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Stability of families of bounded functors
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped ZeroObject

namespace TriCat

variable {C D : TriCat} {F : C ⥤ D}

/-- Like `Stable.image`, with fullness required only on the source family. -/
theorem Stable.imageOn {p} (h : C.Stable p) (ex : Exact F)
    (lift : ∀ {X Y}, p X → p Y → Function.Surjective (F.map : (X ⟶ Y) → _)) :
    D.Stable (TriCat.image F p) := by
  refine .of_susp ?_ ?_ ?_
  · exact ⟨0,h.zero,⟨(ex.isZero (isZero_zero _)).iso (isZero_zero _)⟩⟩
  · intro X Y s
    constructor
    · rintro ⟨Y,hy,⟨i⟩⟩
      obtain ⟨X,t⟩ := C.exists_loop Y
      exact ⟨X,(h.susp t).mp hy, ((t.map ex).of_iso (.refl _) i).iso' s⟩
    · rintro ⟨X,hx,⟨i⟩⟩
      obtain ⟨Y,t⟩ := C.exists_susp X
      exact ⟨Y,(h.susp t).mpr hx, ((t.map ex).of_iso i (.refl _)).iso s⟩
  · rintro X Y Z e ⟨X,hx,⟨i⟩⟩ ⟨Z,hz,⟨j⟩⟩
    obtain ⟨W,s⟩ := C.exists_loop Z
    obtain ⟨f,g,t⟩ := (e.of_iso i.symm (.refl _) j.symm).rot' (s.map ex)
    obtain ⟨f,rfl⟩ := lift ((h.susp s).mp hz) hx f
    obtain ⟨Y,_,t'⟩ := C.cone f
    exact ⟨Y,h.right t'.ext ((h.susp s).mp hz) hx,
      ((ex t').cone_iso t).nonempty⟩

end TriCat

namespace Price

open DG

variable {C D : DGCat.{0}} [Stable C] [Stable D]
  (P : Price C.triCat) (Q : Price D.triCat)

private lemma susp_bdd {F G : Enh C D} (s : (C ⇉ D).triCat.susp F G) :
    P.MapBounded Q G.h ↔ P.MapBounded Q F.h := by
  have u (X) : D.triCat.susp (F.h.obj X) (G.h.obj X) :=
    s.map (vert D (K := C.bar) X).exact
  constructor
  · rintro ⟨⟨a,h⟩,k,hk⟩
    refine ⟨⟨a+1,?_,?_⟩, k, fun X => (Q.mass_susp (u X)).ge.trans (hk X)⟩
    · intro p X t r hr
      exact (Q.high_susp (u X)).mp (h.ge t (by linarith))
    · intro p X t
      exact Q.low_shift (u X) (h.low t) (by linarith)
  · rintro ⟨⟨a,h⟩,k,hk⟩
    refine ⟨⟨a+1,?_,?_⟩, k, fun X => (Q.mass_susp (u X)).le.trans (hk X)⟩
    · intro p X t r hr
      exact Q.high_shift (u X) (h.ge t (show r < _ by linarith)) (by linarith)
    · intro p X t
      rw [← add_assoc]
      exact (Q.low_susp (u X)).mpr (h.low t)

lemma stable_functor_bounded :
    (C ⇉ D).triCat.Stable (fun F => P.MapBounded Q F.h) := by
  refine .of_susp ?_ (susp_bdd P Q) ?_
  · have z (X) : IsZero ((0 : (C ⇉ D).triCat).h.obj X) :=
      (vert D (K := C.bar) X).exact.isZero (isZero_zero _)
    exact ⟨⟨0, fun _ X _ _ _ => Q.high_zero _ (z X), fun _ X _ => Q.low_zero _ (z X)⟩,
      0, fun X => by rw [zero_mul,Q.mass_of_isZero (z X)]⟩
  · rintro F G H t ⟨⟨a,f⟩,k,hk⟩ ⟨⟨b,g⟩,l,hl⟩
    have u (X) : D.triCat.ext (F.h.obj X) (G.h.obj X) (H.h.obj X) :=
      t.map (vert D (K := C.bar) X).exact
    refine ⟨⟨max a b, ?_, ?_⟩, k+l, fun X => ?_⟩
    · intro p X e q hq
      exact Q.high_ext (u X) (f.ge e (by linarith [le_max_left a b]))
        (g.ge e (by linarith [le_max_right a b]))
    · intro p X e
      exact Q.low_ext (u X) (Q.low_mono (f.low e) (by gcongr; exact le_max_left ..))
        (Q.low_mono (g.low e) (by gcongr; exact le_max_right ..))
    · rw [add_mul]
      exact (Q.mass_triangle (u X)).trans (add_le_add (hk X) (hl X))

end OAI.NumberTheory.Langlands.Price
