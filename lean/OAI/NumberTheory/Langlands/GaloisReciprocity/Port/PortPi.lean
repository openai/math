module

public import OAI.NumberTheory.Langlands.SurfacePort
public import OAI.NumberTheory.Langlands.FPi

/-!
# Products of ports

Projections, reindexing, and the product port for finite products of alphabets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Port

open Function Lab

variable {ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν]
variable {A B C : ι → Alphabet} {D : Alphabet}

/-- Product of a family of ports. -/
def pi (f : ∀ i, Port (A i) (B i)) : Port (fpi A) (fpi B) where
  get x i := (f i).get (x i)
  put x z i := (f i).put (x i) (z i)
  get_put _ _ := funext fun _ ↦ get_put ..
  put_get _ := funext fun _ ↦ put_get ..
  put_put _ _ _ := funext fun _ ↦ put_put ..

@[simp] theorem get_pi (f : ∀ i, Port (A i) (B i)) (x : fpi B) (i : ι) :
    (pi f).get x i = (f i).get (x i) := rfl

@[simp] theorem put_pi (f : ∀ i, Port (A i) (B i)) (x : fpi B) (z : fpi A) (i : ι) :
    (pi f).put x z i = (f i).put (x i) (z i) := rfl

@[simp] theorem pi_refl : (pi fun i ↦ refl (A i)) = refl _ := rfl

theorem pi_trans (f : ∀ i, Port (A i) (B i)) (g : ∀ i, Port (B i) (C i)) :
    (pi fun i ↦ (f i).trans (g i)) = (pi f).trans (pi g) := rfl

variable (A)

open Classical in
/-- Port at one coordinate. -/
def coord (i : ι) : Port (A i) (fpi A) where
  get x := x i
  put x z := update x i z
  get_put _ _ := update_self ..
  put_get _ := update_eq_self ..
  put_put _ _ _ := update_idem ..

@[simp] theorem get_coord (i : ι) (x : fpi A) : (coord A i).get x = x i := rfl

theorem put_coord [DecidableEq ι] (i : ι) (x : fpi A) (z : A i) :
    (coord A i).put x z = update x i z := by
  unfold coord
  dsimp
  congr!

@[simp] theorem put_coord_self (i : ι) (x : fpi A) (z : A i) :
    (coord A i).put x z i = z := by
  classical
  rw [put_coord, update_self]

@[simp] theorem put_coord_of_ne {j i : ι} (h : j ≠ i) (x : fpi A) (z : A i) :
    (coord A i).put x z j = x j := by
  classical
  rw [put_coord, update_of_ne h]

theorem apart_coord {i j : ι} (h : i ≠ j) : Apart (coord A i) (coord A j) := by
  classical
  intro x a b
  simp only [put_coord]
  exact update_comm h.symm ..

variable {A}

theorem coord_pi (f : ∀ i, Port (A i) (B i)) (i : ι) :
    (coord A i).trans (pi f) = (f i).trans (coord B i) := by
  apply ext
  intro x z
  funext j
  by_cases h : j = i
  · subst j; simp
  simp [h]

theorem ext_coord {p q : Port (fpi A) D}
    (h : ∀ i, (coord A i).trans p = (coord A i).trans q) : p = q := by
  classical
  apply ext
  intro x z
  have hg : p.get x = q.get x :=
    funext fun i ↦ congrArg (get · x) (h i)
  let := Fintype.ofFinite ι
  let zs (s : Finset ι) : fpi A := fun i ↦ if i ∈ s then z i else p.get x i
  suffices ∀ s, p.put x (zs s) = q.put x (zs s) by simpa [zs] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : zs ∅ = p.get x := by simp [zs]
    rw [this, put_get, hg, put_get]
  | insert i s h' ih =>
    have hi : zs (insert i s) = (coord A i).put (zs s) (z i) := by
      funext j
      by_cases hij : j = i
      · subst j; simp [zs]
      simp [hij, zs]
    have hi' (p : Port (fpi A) D) :
        p.put x (zs (insert i s)) = ((coord A i).trans p).put (p.put x (zs s)) (z i) := by
      rw [hi, put_trans, get_put, put_put]
    rw [hi', hi' q, h i, ih]

variable (A)

theorem exists_select (e : κ ↪ ι) :
    ∃ p : Port (fpi (fun j ↦ A (e j))) (fpi A),
      (∀ x j, p.get x j = x (e j)) ∧
      (∀ x z j, p.put x z (e j) = z j) ∧
      (∀ i ∉ Set.range e, ∀ x z, p.put x z i = x i) := by
  classical
  let put (x : fpi A) (z : fpi (fun j ↦ A (e j))) (i : ι) : A i :=
    if h : ∃ j, e j = i then h.choose_spec ▸ z h.choose else x i
  have hp (x z j) : put x z (e j) = z j := by
    let h : ∃ j', e j' = e j := ⟨j, rfl⟩
    dsimp only [put]
    rw [dite_eq_left h]
    suffices ∀ j' (h' : e j' = e j), (h' ▸ z j' : A (e j)) = z j from this _ _
    intro j' h'
    obtain rfl := e.injective h'
    rfl
  have hq (i) (h : i ∉ Set.range e) (x z) : put x z i = x i := dite_eq_right h
  let p : Port (fpi (fun j ↦ A (e j))) (fpi A) := {
    get x j := x (e j)
    put := put
    get_put x z := funext fun _ ↦ hp ..
    put_get x := by
      funext i
      by_cases h : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := h
        exact hp x (fun j ↦ x (e j)) j
      exact hq i h x (fun j ↦ x (e j))
    put_put _ _ _ := by
      funext i
      by_cases h : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := h; simp [hp]
      simp [hq i h]
  }
  exact ⟨p, fun _ _ ↦ rfl, hp, hq⟩

/-- Retain a subtuple, in specified order. -/
def select (e : κ ↪ ι) : Port (fpi (fun j ↦ A (e j))) (fpi A) :=
  (exists_select A e).choose

variable (e : κ ↪ ι)

@[simp] theorem get_select (x : fpi A) (j : κ) :
    (select A e).get x j = x (e j) := (exists_select A e).choose_spec.1 x j

@[simp] theorem put_select (x : fpi A) (z) (j : κ) :
    (select A e).put x z (e j) = z j := (exists_select A e).choose_spec.2.1 x z j

@[simp] theorem put_select_of_notMem {i : ι} (h : i ∉ Set.range e) (x : fpi A) (z) :
    (select A e).put x z i = x i := (exists_select A e).choose_spec.2.2 i h x z

@[simp] theorem coord_select (j : κ) :
    (coord (fun j ↦ A (e j)) j).trans (select A e) = coord A (e j) := by
  apply ext
  intro x z
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨k, rfl⟩ := h
    by_cases h : k = j
    · subst k; simp
    simp [h]
  · have : i ≠ e j := fun eq ↦ h ⟨j, eq.symm⟩
    simp [h, this]

@[simp] theorem coord_select_const (D : Alphabet) (j : κ) :
    (coord (fun _ ↦ D) j).trans (select (fun _ ↦ D) e) =
      coord (fun _ ↦ D) (e j) := coord_select (fun _ ↦ D) e j

theorem select_refl : select A (.refl _) = refl (fpi A) :=
  ext_coord fun _ ↦ coord_select ..

theorem select_trans (d : ν ↪ κ) :
    select A (d.trans e) = (select (fun j ↦ A (e j)) d).trans (select A e) := by
  apply ext_coord
  intro i
  rw [coord_select]
  change coord A (e (d i)) =
    ((coord (fun i ↦ A (e (d i))) i).trans (select (fun j ↦ A (e j)) d)).trans (select A e)
  rw [coord_select (fun j ↦ A (e j)) d i, coord_select]

variable {A}

theorem select_pi (f : ∀ i, Port (A i) (B i)) :
    (select A e).trans (pi f) =
      (pi fun j ↦ f (e j)).trans (select B e) := by
  apply ext_coord
  intro i
  rw [← trans_assoc, coord_select, coord_pi, ← trans_assoc _ (pi _) (select B e),
    coord_pi, trans_assoc, coord_select]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Port
