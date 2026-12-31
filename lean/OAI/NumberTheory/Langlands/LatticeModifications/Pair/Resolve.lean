module

public import OAI.NumberTheory.Langlands.TriCat.Ribbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Rows
public import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.AFExact

/-!
# A resolution gives a laced test

This only uses triangle rotation; missing shift coherences do
not matter, since different rows do not need to be related to
shifts of arrows along the center.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open _root_.CategoryTheory Limits

private lemma walk {T : ℤ → Type*} (r : ∀ j, T j → T (j+1) → Prop) (z : T 0)
    (next : ∀ j (x : T j), ∃ y, r j x y)
    (prev : ∀ (j k) (e : j+1 = k) (y : T k), ∃ x, r j x (cast (congrArg T e.symm) y)) :
    ∃ t : ∀ j, T j, t 0 = z ∧ ∀ j, r j (t j) (t (j+1)) := by
  let t (j : ℤ) : T j := Int.inductionOn' (motive := T) j 0 z
    (fun j _ x => (next j x).choose)
    (fun j _ y => (prev (j-1) j (by omega) y).choose)
  have down (k) (h : k ≤ 0) :
      r (k-1) (t (k-1)) (cast (congrArg T (show k = k-1+1 by omega)) (t k)) := by
    unfold t
    rw [Int.inductionOn'_sub_one h]
    exact (prev (k-1) k (by omega) (t k)).choose_spec
  refine ⟨t, Int.inductionOn'_self (motive := T), fun j => ?_⟩
  by_cases h : 0 ≤ j
  · unfold t
    rw [Int.inductionOn'_add_one h]
    exact (next ..).choose_spec
  · have td (k l) (e : k = l) : cast (congrArg T e) (t k) = t l := by subst l; rfl
    have he := down (j+1) (by omega)
    rw [td _ _ (by omega), add_sub_cancel_right] at he
    exact he

variable {C : TriCat.{0}}

private structure Term (A B D : C) where
  f : A ⟶ B
  g : B ⟶ D
  tri : C.tri f g

private lemma extend (A B D : Tower C)
    (z : Term (A.obj 0) (B.obj 0) (D.obj 0)) :
    ∃ t : ∀ j, Term (A.obj j) (B.obj j) (D.obj j),
      t 0 = z ∧ ∀ j, ∃ h, C.tri (t j).g h ∧ C.tri h (t (j+1)).f := by
  refine walk (T := fun j => Term (A.obj j) (B.obj j) (D.obj j))
    (fun _ x y => ∃ h, C.tri x.g h ∧ C.tri h y.f) z ?_ ?_
  · intro j x
    obtain ⟨_,a⟩ := x.tri.rot (A.step j)
    obtain ⟨_,b⟩ := a.rot (B.step j)
    obtain ⟨_,c⟩ := b.rot (D.step j)
    exact ⟨⟨_,_,c⟩, _, a,b⟩
  · rintro j _ rfl y
    obtain ⟨_,b⟩ := y.tri.rot' (D.step j)
    obtain ⟨_,a⟩ := b.rot' (B.step j)
    obtain ⟨_,c⟩ := a.rot' (A.step j)
    exact ⟨⟨_,_,c⟩, _, a,b⟩

variable {E : Ac.{0}} [Abel E]

omit [Abel E] in
private lemma sample_zero {F : AF C.ac E} (T : Tower C)
    (h : IsZero (T.obj 0)) (j) : IsZeroA (F.sample (T.obj j)) := by
  have a := TriCat.shift_ind h (fun k => (T.step k).isZero_iff.symm) j
  exact F.map_isZero (a.eq_of_src _ _)

/-- Realization of test lacing via a resolution on the central objects. -/
public theorem Laced.of_resolved {F : AF C.ac E} (co : F.Cohom) (T : ℕ → Tower C)
    {d : ∀ k, (T k).obj 0 ⟶ (T (k+1)).obj 0} {n}
    (r : TriCat.Resolved d n) :
    Laced n (fun k j => F.sample ((T k).obj j)) (fun k => F.onTri (d k)) := by
  obtain ⟨R,last⟩ := r
  let V k := tower (R.Z k)
  choose t z ex using fun k => extend (V k) (T k) (V (k+1)) ⟨_, _, R.tri k⟩
  choose h gh hf using ex
  let L : Lace (fun k j => F.sample ((T k).obj j)) (fun k => F.onTri (d k)) :=
    { Z := fun k j => F.sample ((V k).obj j)
      f := fun k j => F.onTri (t k j).f
      g := fun k j => F.onTri (t k j).g
      h := fun k j => F.onTri (h k j)
      fg := fun k j => co (t k j).tri
      gh := fun k j => co (gh k j)
      hf := fun k j => co (hf k j)
      edge := fun k => by
        rw [z, z (k+1), ← F.onTri_comp]
        exact congrArg F.onTri (R.comp k) }
  exact ⟨L, sample_zero (V 0) R.zero, fun k hk => sample_zero (V k) (last _ hk)⟩

public theorem Laced.of_iso {n} {X Y : ℕ → ℤ → E}
    {d : ∀ k, Mor (X k 0) (X (k+1) 0)} {f : ∀ k, Mor (Y k 0) (Y (k+1) 0)}
    (hx : Laced n X d) (e : ∀ k j, IsoA (X k j) (Y k j))
    (comm : ∀ k, d k ≫ₐ (e _ _).hom = (e _ _).hom ≫ₐ f k) :
    Laced n Y f := by
  obtain ⟨L,hz,ht⟩ := hx
  let M : Lace Y f :=
    { Z := L.Z
      f := fun k j => L.f k j ≫ₐ (e _ _).hom
      g := fun k j => (e _ _).inv ≫ₐ L.g k j
      h := L.h
      fg := fun k j => (L.fg k j).of_iso (.refl _) (e _ _) (.refl _) (by simp) (by simp)
      gh := fun k j => (L.gh k j).of_iso (e _ _) (.refl _) (.refl _) (by simp) (by simp)
      hf := fun k j => (L.hf k j).of_iso (.refl _) (.refl _) (e _ _) (by simp) (by simp)
      edge := fun k => by
        rw [Mor.seq_assoc, ← Mor.seq_assoc (L.g k 0), L.edge, comm, IsoA.inv_hom_seq] }
  exact ⟨M,hz,ht⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
