module

public import OAI.NumberTheory.Transcendence.Geo.Cx.BackTower
public import OAI.NumberTheory.Transcendence.Geo.Cx.Semi

/-!
# Semisimplicial complexes

The associated `BackTower` has alternating-face differential.
For cosimplicial directions see `Cx.Semi`.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u v

namespace OAI.NumberTheory.Transcendence.Cx

@[ext] structure BackSemi (X : ℕ → Cx) where
  face {n} (i : Fin (n+2)) : X (n+1) ⟶ₖ X n
  face_face {n} {i j : Fin (n+2)} (h : i ≤ j) :
    (face i).comp (face j.succ) = (face j).comp (face i.castSucc)

namespace BackSemi
open Semi (alt)

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}}
  {n : ℕ} {i : ℤ} {R : Type*} [Ring R]
  (F : BackSemi X) (G : BackSemi Y)

@[implicit_reducible] def tower : BackTower X where
  d _ := alt F.face
  d_d n := by
    rw [Semi.comp_alt]
    simp_rw [Semi.alt_comp]
    exact Semi.alt_alt _ (fun _ _ h => F.face_face h)

lemma d (n : ℕ) : F.tower.d n = alt F.face := rfl

lemma d_zero : F.tower.d 0 = F.face 0 - F.face 1 := by simp [d, Semi.alt_succ]

abbrev tot := F.tower.tot

lemma isLinear [∀ n, (X n).Scalar R]
    (h : ∀ {n} (i : Fin (n+2)), (F.face i).Linear R) : F.tower.IsLinear R where
  linear n := by
    intro i r x
    rw [d]
    simpa [← Semi.alt_smul] using Semi.alt_congr (fun j => h j i r x)

/-- Compatible families yield tower maps. -/
def hom (f : ∀ n, X n ⟶ₖ Y n)
    (h : ∀ {n} (i : Fin (n+2)), (G.face i).comp (f (n+1)) = (f n).comp (F.face i)) :
    F.tower.Hom G.tower where
  app := f
  comm _ := by rw [d, d, Semi.alt_comp, Semi.comp_alt]; exact Semi.alt_congr h

@[simp] lemma hom_app (f : ∀ n, X n ⟶ₖ Y n) (h) (n) : (F.hom G f h).app n = f n := rfl

def colHomotopy {f g : F.tower.Hom G.tower}
    (P : ∀ n, Homotopy (f.app n) (g.app n))
    (h : ∀ {n} (j : Fin (n+2)) (i) (x),
        (P n).s i ((F.face j).f i x) = (G.face j).f _ ((P (n+1)).s i x)) :
    BackTower.ColHomotopy f g where
  app := P
  comm _ _ _ := by simp [d, h]

lemma sepAug {A : Cx} (a : X 0 ⟶ₖ A)
    (h : a.comp (F.face 0) = a.comp (F.face 1)) : a.comp (F.tower.d 0) = 0 := by
  rw [d, Semi.comp_alt]; simp [Semi.alt_succ, h]

/-- Extra degeneracy repeating the very first vertex. -/
def splitting {A : Cx} (a : X 0 ⟶ₖ A)
    (r : A ⟶ₖ X 0) (s : ∀ n, X n ⟶ₖ X (n+1))
    (hr : a.comp r = Hom.id _)
    (hz : ∀ n, (F.face 0).comp (s n) = Hom.id _)
    (ho : (F.face 1).comp (s 0) = r.comp a)
    (hs : ∀ {n} (i : Fin (n+2)), (F.face i.succ).comp (s (n+1)) = (s n).comp (F.face i)) :
    F.tower.Splitting a where
  r := r
  s := s
  retract := hr
  zero := by rw [d, Semi.alt_comp]; simp [Semi.alt_succ, hz, ho]
  succ n := by
    rw [d, d, Semi.alt_comp, Semi.comp_alt, Semi.alt_succ, hz]
    simp only [hs]

section
variable (A : Cx.{u})
@[implicit_reducible] def const : BackSemi (fun _ => A) where
  face _ := Hom.id _
  face_face _ := rfl

@[simp] lemma const_face (i : Fin (n+2)) : (const A).face i = Hom.id _ := rfl

def constSplitting : (const A).tower.Splitting (Hom.id A) :=
  splitting _ _ (Hom.id _) (fun _ => Hom.id _) rfl (fun _ => rfl) rfl (fun _ => rfl)


def constAug : (const A).tot ⟶ₖ A :=
  (const A).tower.aug (Hom.id _) (sepAug (const A) (Hom.id _) rfl)

lemma qiso_constAug : (constAug A).Qiso := (constSplitting A).qiso_aug _

lemma qiso_const_ι : (const A).tower.ι.Qiso := by
  apply (qiso_constAug A).cancel_left
  rw [constAug, BackTower.aug_ι]
  simp

end
end BackSemi
end OAI.NumberTheory.Transcendence.Cx
