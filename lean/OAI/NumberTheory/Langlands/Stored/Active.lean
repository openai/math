module

public import OAI.NumberTheory.Langlands.StorageBasic
public import OAI.NumberTheory.Langlands.Active.TensorActive
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Storage for active arrows

Consider the premonoidal calculus on active arrows, i.e. `Active F` for a passive
category `N` of wires, realized via `F : AF N C`. We axiomatize the situation where
active arrows have "storage positions" (or "hidden spectator wires") that can be moved
around. Arrows stored disjointly commute.

* `Stored S A` equips the active arrows with moves by the store S, compatible with
  all operations; `D.Supports r f` means f is supported in a region r of the store.
  Every active arrow has a tiny support. Disjointly stored arrows commute. Moves fixing
  all but a tiny region are given by scalar conjugation.
* `Stored.IsHandle`: optional "swap" to release a specified tiny piece of the storage
  into an explicit spectator wire.

As with `Storage`, support is by invariance. Even for the concrete cylinder examples,
we guard against confusing invariance with the actual use of only the specified storage.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- Storage on the active arrows. -/
structure Stored (S : Store) {N C : Ac} [Tensor N] {F : AF N C} (A : Active F) where
  /-- Rename storage positions. -/
  move : S.Move → {X Y : N} → Mor (F X) (F Y) → Mor (F X) (F Y)
  move_one {X Y : N} (f : Mor (F X) (F Y)) : move 1 f = f
  move_mul (m n : S.Move) {X Y : N} (f : Mor (F X) (F Y)) :
    move (m * n) f = move m (move n f)
  move_passive (m : S.Move) {X Y : N} (f : Mor X Y) :
    move m (F.map f) = F.map f
  move_seq (m : S.Move) {X Y Z : N} (f : Mor (F X) (F Y)) (g : Mor (F Y) (F Z)) :
    move m (f ≫ₐ g) = move m f ≫ₐ move m g
  move_add (m : S.Move) {X Y : N} (f g : Mor (F X) (F Y)) :
    move m (f + g) = move m f + move m g
  move_wr (m : S.Move) {X Y : N} (f : Mor (F X) (F Y)) (Z : N) :
    move m (A.wr f Z) = A.wr (move m f) Z
  exists_tiny' {X Y : N} (f : Mor (F X) (F Y)) :
    ∃ r, S.Tiny r ∧ ∀ {m n}, S.Agree r m n → move m f = move n f
  commute_move {m n : S.Move} (hd : Disjoint (S.act m ⊤) (S.act n ⊤)) {X Y U V : N}
    (f : Mor (F X) (F Y)) (g : Mor (F U) (F V)) : A.Commute (move m f) (move n g)
  inner' {r : S.Region} (ht : S.Tiny r) {m : S.Move} (hm : S.Agree rᶜ m 1) :
    ∃ u : IsoA (F (tUnit N)) (F (tUnit N)),
      (∀ {j k}, S.Agree r j k → move j u.hom = move k u.hom) ∧
      ∀ {X Y : N} (f : Mor (F X) (F Y)),
        A.wr f (tUnit N) ≫ₐ A.wl Y u.hom = A.wl X u.hom ≫ₐ A.wr (move m f) (tUnit N)

namespace Stored

attribute [simp] move_one move_mul move_passive move_seq move_add move_wr

variable {S : Store} {N C : Ac} [Tensor N] {F : AF N C} {A : Active F}
variable (D : Stored S A) {X Y Z U V E : N} {f : Mor (F X) (F Y)}
variable {r t : S.Region} {m n : S.Move}

/-- Storage on active arrows. -/
def storage (X Y : N) : Storage S (Mor (F X) (F Y)) where
  move m := D.move m
  move_one := D.move_one
  move_mul m n := D.move_mul m n
  exists_tiny' := D.exists_tiny'

theorem move_injective (m : S.Move) : Function.Injective fun f : Mor (F X) (F Y) => D.move m f :=
  (D.storage X Y).move_injective m

/-- Moving f depends only on where positions in r are sent. -/
def Supports (r : S.Region) (f : Mor (F X) (F Y)) : Prop :=
  ∀ ⦃m n⦄, S.Agree r m n → D.move m f = D.move n f

theorem exists_tiny (f : Mor (F X) (F Y)) : ∃ r, S.Tiny r ∧ D.Supports r f :=
  D.exists_tiny' f

theorem inner (ht : S.Tiny r) (hm : S.Agree rᶜ m 1) :
    ∃ u : IsoA (F (tUnit N)) (F (tUnit N)), D.Supports r u.hom ∧
      ∀ {X Y : N} (f : Mor (F X) (F Y)),
        A.wr f (tUnit N) ≫ₐ A.wl Y u.hom = A.wl X u.hom ≫ₐ A.wr (D.move m f) (tUnit N) :=
  D.inner' ht hm

@[simp]
theorem move_aid (m : S.Move) (X : N) : D.move m (aid (F X)) = aid (F X) := by
  rw [← F.map_aid, move_passive]

@[simp]
theorem move_zero (m : S.Move) (X Y : N) : D.move m (0 : Mor (F X) (F Y)) = 0 := by
  rw [← F.map_zero, move_passive]

def moveAdd (m : S.Move) (X Y : N) : Mor (F X) (F Y) →+ Mor (F X) (F Y) where
  toFun := D.move m
  map_zero' := D.move_zero m X Y
  map_add' := D.move_add m

@[simp]
theorem move_neg (m : S.Move) (f : Mor (F X) (F Y)) : D.move m (-f) = - D.move m f :=
  (D.moveAdd m X Y).map_neg f

@[simp]
theorem move_sub (m : S.Move) (f g : Mor (F X) (F Y)) :
    D.move m (f - g) = D.move m f - D.move m g :=
  (D.moveAdd m X Y).map_sub f g

@[simp]
theorem move_wl (m : S.Move) (X : N) (f : Mor (F Y) (F Z)) :
    D.move m (A.wl X f) = A.wl X (D.move m f) := by
  simp only [Active.wl, move_seq, move_passive, move_wr]

@[simp]
theorem move_map (m : S.Move) (f : Mor (F X) (F Y)) (g : Mor (F U) (F V)) :
    D.move m (A.map f g) = A.map (D.move m f) (D.move m g) := by
  simp only [Active.map, move_seq, move_wr, move_wl]

/-- Move an isomorphism. -/
def moveIso (m : S.Move) (e : IsoA (F X) (F Y)) : IsoA (F X) (F Y) where
  hom := D.move m e.hom
  inv := D.move m e.inv
  hom_inv := by rw [← move_seq, e.hom_inv, move_aid]
  inv_hom := by rw [← move_seq, e.inv_hom, move_aid]

theorem moveIso_hom (m : S.Move) (e : IsoA (F X) (F Y)) :
    (D.moveIso m e).hom = D.move m e.hom := rfl

theorem moveIso_inv (m : S.Move) (e : IsoA (F X) (F Y)) :
    (D.moveIso m e).inv = D.move m e.inv := rfl

@[simp]
theorem supports_top (f : Mor (F X) (F Y)) : D.Supports ⊤ f :=
  (D.storage X Y).supports_top f

theorem supports_move (m : S.Move) (f : Mor (F X) (F Y)) :
    D.Supports (S.act m ⊤) (D.move m f) :=
  (D.storage X Y).supports_move m f

@[simp]
theorem supports_passive (r : S.Region) (f : Mor X Y) : D.Supports r (F.map f) := by
  intro m n _
  rw [move_passive, move_passive]

@[simp]
theorem supports_aid (r : S.Region) (X : N) : D.Supports r (aid (F X)) := by
  intro m n _
  rw [move_aid, move_aid]

@[simp]
theorem supports_zero (r : S.Region) (X Y : N) : D.Supports r (0 : Mor (F X) (F Y)) := by
  intro m n _
  rw [move_zero, move_zero]

namespace Supports

variable {D}

theorem storage (hf : D.Supports r f) : (D.storage X Y).Supports r f := hf

theorem mono (hf : D.Supports r f) (hrt : r ≤ t) : D.Supports t f := hf.storage.mono hrt

theorem inf (hf : D.Supports r f) (ht : D.Supports t f) : D.Supports (r ⊓ t) f :=
  hf.storage.inf ht

theorem shrink (hf : D.Supports r f) : ∃ t, S.Tiny t ∧ t ≤ r ∧ D.Supports t f :=
  hf.storage.shrink

theorem fix (hf : D.Supports r f) (h : S.Agree r m 1) : D.move m f = f :=
  hf.storage.fix h

theorem move (hf : D.Supports r f) (m : S.Move) :
    D.Supports (S.act m r) (D.move m f) :=
  hf.storage.move m

theorem add (hf : D.Supports r f) {g : Mor (F X) (F Y)} (hg : D.Supports r g) :
    D.Supports r (f + g) := by
  intro m n h
  rw [move_add, move_add, hf h, hg h]

theorem neg (hf : D.Supports r f) : D.Supports r (-f) := by
  intro m n h
  rw [move_neg, move_neg, hf h]

theorem sub (hf : D.Supports r f) {g : Mor (F X) (F Y)} (hg : D.Supports r g) :
    D.Supports r (f - g) := by
  intro m n h
  rw [move_sub, move_sub, hf h, hg h]

theorem seq (hf : D.Supports r f) {g : Mor (F Y) (F Z)} (hg : D.Supports r g) :
    D.Supports r (f ≫ₐ g) := by
  intro m n h
  rw [move_seq, move_seq, hf h, hg h]

theorem wr (hf : D.Supports r f) (Z : N) : D.Supports r (A.wr f Z) := by
  intro m n h
  rw [move_wr, move_wr, hf h]

theorem wl (hf : D.Supports r f) (Z : N) : D.Supports r (A.wl Z f) := by
  intro m n h
  rw [move_wl, move_wl, hf h]

theorem map (hf : D.Supports r f) {g : Mor (F U) (F V)} (hg : D.Supports r g) :
    D.Supports r (A.map f g) :=
  (hf.wr U).seq (hg.wl Y)

theorem inv {e : IsoA (F X) (F Y)} (hf : D.Supports r e.hom) : D.Supports r e.inv := by
  intro m n h
  have : D.moveIso m e = D.moveIso n e := IsoA.ext (hf h)
  rw [← moveIso_inv, ← moveIso_inv, this]

/-- Disjoint supports imply commutation. -/
theorem commute (hf : D.Supports r f) {g : Mor (F U) (F V)} (hg : D.Supports t g)
    (h : Disjoint r t) : A.Commute f g := by
  obtain ⟨m, n, hmn, hm, hn⟩ := Storage.exists_apart hf.storage hg.storage h
  rw [← hm, ← hn]
  exact D.commute_move hmn f g

theorem commute_all (hf : D.Supports ⊥ f) (g : Mor (F U) (F V)) : A.Commute f g :=
  hf.commute (D.supports_top g) disjoint_bot_left

end Supports

/-- Any isomorphism can be moved into the specified bank. -/
theorem exists_iso (hb : S.Bank r) (e : IsoA (F X) (F Y)) :
    ∃ e : IsoA (F X) (F Y), D.Supports r e.hom := by
  obtain ⟨m, hm⟩ := hb
  exact ⟨D.moveIso m e, (D.supports_move m e.hom).mono hm⟩

/-- An involution which can "swap" storage in region t onto an explicit spectator
wire E. -/
structure IsHandle (t : S.Region) (s : Mor (F E) (F E)) : Prop where
  supports : D.Supports t s
  invol : s ≫ₐ s = aid (F E)
  release {X Y : N} (f : Mor (F X) (F Y)) : D.Supports tᶜ (A.wl X s ≫ₐ A.wr f E ≫ₐ A.wl Y s)

namespace IsHandle

variable {D} {s : Mor (F E) (F E)}

theorem release_sdiff (hs : D.IsHandle t s) (hf : D.Supports r f) :
    D.Supports (r \ t) (A.wl X s ≫ₐ A.wr f E ≫ₐ A.wl Y s) := by
  have hu := hs.supports.mono (le_sup_right (a := r))
  have ha := (hu.wl X).seq (((hf.mono le_sup_left).wr E).seq (hu.wl Y))
  simpa only [inf_sup_right, inf_compl_eq_bot, sup_bot_eq, sdiff_eq] using ha.inf (hs.release f)

theorem release_free (hs : D.IsHandle t s) (hf : D.Supports t f) :
    D.Supports ⊥ (A.wl X s ≫ₐ A.wr f E ≫ₐ A.wl Y s) := by
  simpa only [sdiff_self] using hs.release_sdiff hf

end IsHandle
end Stored
end OAI.NumberTheory.Langlands
