module

public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Near
public import OAI.NumberTheory.Transcendence.Geo.Topos.Cech

/-!
# The Čech nerve

* Criterion for extra degeneracies on stalks (`Semi.extra_of_vertices`).
* Explicit tuple model (`cech.nerve`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Sh

variable {S : Site} {T : Site}
variable {U : Sh S} {V : Sh S}

namespace Semi
variable {X : ℕ → Sh S} (F : Semi X) (a : (X 0).Hom U)

lemma extra_of_vertices (p : S.pt)
    {D : Type*} (f : D → U p) (hf : Function.Surjective f)
    (v : ∀ n, Fin (n+1) → X n p → D)
    (aug : ∀ x, a p x = f (v 0 0 x))
    (face : ∀ n (i : Fin (n+2)) j x, v n j (F.face i p x) = v _ (i.succAbove j) x)
    (same : ∀ n i j x, f (v n i x) = f (v n j x))
    (inj : ∀ n x y, (∀ i, v n i x = v n i y) → x = y)
    (surj : ∀ n (t : Fin (n+1) → D), (∀ i j, f (t i) = f (t j)) →
      ∃ x, ∀ i, v n i x = t i) :
    Nonempty (F.Extra a p) := by
  choose g hg using hf
  choose r hr using (fun y => surj 0 (fun _ => g y) (fun _ _ => rfl))
  let t (n : ℕ) (x : X n p) : Fin (n+2) → D :=
    Fin.cons (g (f (v n 0 x))) (fun i => v n i x)
  have ht (n x i) : f (t n x i) = f (v n 0 x) := by
    cases i using Fin.cases
    · exact hg _
    · simp only [t, Fin.cons_succ]
      exact same ..
  choose s hs using fun n x =>
    surj (n+1) (t n x) (fun i j => (ht n x i).trans (ht n x j).symm)
  refine ⟨⟨r,s,fun y => by rw [aug, hr, hg],?_,?_,?_⟩⟩
  · intro n x
    exact inj n _ _ fun i => by rw [face, hs]; simp [t]
  · intro x
    refine inj _ _ _ fun i => ?_
    obtain rfl : i = 0 := by omega
    rw [hr, aug, face, hs]
    rfl
  · intro n i x
    refine inj _ _ _ fun j => ?_
    rw [face, hs, hs]
    cases j using Fin.cases
    · rw [Fin.succ_succAbove_zero]
      exact congrArg g (by rw [face]; exact same ..)
    · simp only [Fin.succ_succAbove_succ, t, Fin.cons_succ, face]

end Semi

namespace cech

variable (a : V.Hom U)

lemma open_tuple (n : ℕ) :
    (Sheets.pi (fun _ : Fin (n+1) => V.sheets)).Open
      (fun p x => ∀ i j, a p (x i) = a p (x j)) :=
  Sheets.open_forall fun i => Sheets.open_forall fun j =>
    (a.map.comp (Sheets.map_eval _ i)).open_equal (a.map.comp (Sheets.map_eval _ j))

end cech

/-- Level n: tuples with a common image. -/
@[implicit_reducible]
def cech (a : V.Hom U) (n : ℕ) : Sh S where
  carrier p := { x : Fin (n+1) → V p // ∀ i j, a p (x i) = a p (x j) }
  sheets := (cech.open_tuple a n).sub

namespace cech

variable (a : V.Hom U) {n m : ℕ}

def pr (i : Fin (n+1)) : (cech a n).Hom V where
  app _ x := x.1 i
  map _ _ h := h i

def act (f : Fin (n+1) → Fin (m+1)) : (cech a m).Hom (cech a n) where
  app _ x := ⟨fun i => x.1 (f i), fun _ _ => x.2 ..⟩
  map _ _ h i := h (f i)

@[implicit_reducible]
def nerve : Semi (cech a) where
  face i := act a i.succAbove
  face_face h := by
    refine Sheets.Hom.ext (funext fun p => funext fun x =>
      Subtype.ext (funext fun k => congrArg x.val ?_))
    exact CategoryTheory.ConcreteCategory.congr_hom (SimplexCategory.δ_comp_δ h) k

def aug (n : ℕ) : (cech a n).Hom U :=
  a.comp (pr a 0)

lemma comp_pr (i : Fin (n+1)) : a.comp (pr a i) = aug a n :=
  Sheets.Hom.ext (funext fun _ => funext fun x => x.2 i 0)

lemma aug_act (f : Fin (n+1) → Fin (m+1)) :
    (aug a n).comp (act a f) = aug a m :=
  comp_pr a (f 0)

lemma isAug : (nerve a).IsAug (aug a 0) :=
  (aug_act a _).trans (aug_act a _).symm

lemma extra (p) (h : Function.Surjective (a p)) :
    Nonempty ((nerve a).Extra (aug a 0) p) :=
  Semi.extra_of_vertices (nerve a) (aug a 0) p (a p) h
    (fun _ i x => x.1 i) (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ i j x => x.2 i j)
    (fun _ _ _ hv => Subtype.ext (funext hv))
    (fun _ t ht => ⟨⟨t,ht⟩,fun _ => rfl⟩)

lemma qiso_aug (h : ∀ p, Function.Surjective (a p))
    (A : CxSh S) (hb : A.BoundedBelow) :
    (((nerve a).cochains A).aug _ ((isAug a).cochains A)).Qiso :=
  (nerve a).qiso_aug_of_extra A (isAug a) hb fun p => extra a p (h p)

def lift {W : Sh S} (t : Fin (n+1) → W.Hom V)
    (h : ∀ p x i j, a p (t i p x) = a p (t j p x)) : W.Hom (cech a n) where
  app p x := ⟨_,h p x⟩
  map _ _ hx i := (t i).map hx

lemma hom_ext {W : Sh S} {f g : W.Hom (cech a n)}
    (h : ∀ i, (pr a i).comp f = (pr a i).comp g) : f = g :=
  Sheets.Hom.ext (funext fun p => funext fun x =>
    Subtype.ext (funext fun i => congrArg (fun k => k p x) (h i)))

lemma bijective_pr_zero (p) :
    Function.Bijective (pr (n := 0) a 0 p) := by
  refine ⟨fun x y h => Subtype.ext (funext fun i => ?_), fun x =>
    ⟨⟨fun _ => x, fun _ _ => rfl⟩,rfl⟩⟩
  obtain rfl : i = 0 := by omega
  exact h

section

variable (g : Geom T S)

abbrev pullHom : (g.pullSh V).Hom (g.pullSh U) := g.pullHom a

lemma pullSheets (n) :
    g.pullSheets (cech a n).sheets = (cech (pullHom a g) n).sheets :=
  Sheets.eq_of_le (fun _ _ h i => g.pull_map (pr a i).map h)

lemma good_pull_iff {W : T.Obj} {s : T.Fam (fun p => cech a n (g p)) W} :
    (g.pullSheets (cech a n).sheets).Good s ↔
      ∀ i, (g.pullSheets V.sheets).Good (fun p x => (s p x).1 i) := by
  rw [pullSheets]; rfl

end

variable {P : Sh T} {Q : Sh T} (b : Q.Hom P)
variable {g : Geom T S} (j : Piece g U P) (k : Piece g V Q)
variable (h : ∀ p x, j.app p (b p x) = a _ (k.app p x))

include h

def piece : (nerve a).Piece (nerve b) g where
  app n := {
    app p x := ⟨fun i => k.app p (x.1 i), fun i l => by rw [← h, ← h, x.2 i l]⟩
    map := fun _ _ hx => (good_pull_iff a g).mpr (fun i => k.map (hx i))
  }
  comm _ _ _ := rfl

lemma aug_piece (n p x) :
    j.app p (aug b n p x) = aug a n _ (((piece a b j k h).app n).app p x) :=
  h p (x.1 0)

end cech
end OAI.NumberTheory.Transcendence.Sh
