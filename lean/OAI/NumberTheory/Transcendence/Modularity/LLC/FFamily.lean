module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FFrames
public import Mathlib.CategoryTheory.Iso

/-! # Families over an away tower

A family of objects over the finite-level points, with move maps,
forgetful maps isomorphisms. We construct transport from an infinite
point `x` at level m to any finite-stage point y over which `x.g`
lies, even if g does not define a move at level m.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open CategoryTheory Filter
open Nat (Primes)

namespace Frames

variable {q : Primes} {d : ℕ} (F : Frames q d)

/-- A family over an away tower; with auxiliary group H. -/
structure Family (H : Type*) [Group H] (C : Type*) [Category* C] where
  obj {m} : F.X m → C
  map {m n} {g : Away q} (r : Reach m n g) (h : H) {x : F.X n} {y : F.X m}
    (e : F.move r x = y) : obj x ⟶ obj y
  identity {m} (x : F.X m) :
    map (.one le_rfl) 1 (F.forget_self x) = 𝟙 _
  compose {l m n} {g g' : Away q} (r : Reach m n g) (s : Reach l m g') (h h')
    {x : F.X n} {y : F.X m} {z : F.X l}
    (e : F.move r x = y) (e' : F.move s y = z) :
    map r h e ≫ map s h' e' =
      map (r.mul s) (h*h') (by rw [F.move_mul r s,e,e'])
  iso {m n} (p : m ≤ n) {x : F.X n} {y : F.X m}
    (e : F.forget p x = y) : IsIso (map (.one p) 1 e)

namespace Family

variable {F} {H : Type*} [Group H] {C : Type*} [Category* C]
variable (T : F.Family H C)
variable {l m n : DLvl q d} {g g' : Away q} {x y : F.Pt}
variable {b : F.X n}

lemma comp_eq {g'' : Away q} {h h' h'' : H}
    {r : Reach m n g} {s : Reach l m g'} {t : Reach l n g''}
    {a : F.X n} {b : F.X m} {c : F.X l}
    {e : F.move r a = b} {e' : F.move s b = c} {e'' : F.move t a = c}
    (eg : g*g' = g'') (eh : h*h' = h'') :
    T.map r h e ≫ T.map s h' e' = T.map t h'' e'' := by
  subst g''; subst h''
  exact T.compose ..

def fall (x : F.Pt) (p : m ≤ n) : T.obj (x n) ⟶ T.obj (x m) :=
  T.map (.one p) 1 (x.compat p)

instance (x : F.Pt) (p : m ≤ n) : IsIso (T.fall x p) := T.iso ..

variable (x m g) in
private lemma exists_transport (h : H) (e : x.shift g n = b) :
    ∃ f : T.obj (x m) ⟶ T.obj b, ∀ {l} (p : m ≤ l) (r : Reach n l g),
      T.fall x p ≫ f = T.map r h ((x.move r).trans e) := by
  obtain ⟨i,p,r⟩ := ((eventually_ge_atTop m).and (Reach.eventually n g)).exists
  refine ⟨inv (T.fall x p) ≫ T.map r h ((x.move r).trans e), ?_⟩
  intro j p' r'
  have a : i ≤ i ⊔ j := le_sup_left
  have b' : j ≤ i ⊔ j := le_sup_right
  have s : Reach n (i ⊔ j) g := r.mono_right a
  have diamond : T.fall x b' ≫ T.fall x p' = T.fall x a ≫ T.fall x p :=
    (show _ = T.fall x (p.trans a) from T.comp_eq (one_mul _) (one_mul _)).trans
      (T.comp_eq (one_mul _) (one_mul _)).symm
  rw [← cancel_epi (T.fall x b'), ← Category.assoc, diamond,
    Category.assoc, IsIso.hom_inv_id_assoc]
  exact (show _ = T.map s h ((x.move s).trans e) from T.comp_eq (one_mul _) (one_mul _)).trans
    (T.comp_eq (one_mul _) (one_mul _)).symm

/-- Transport; independent of all choices by `fall_transport`. -/
@[no_expose] def transport (x : F.Pt) (m : DLvl q d) (g : Away q) (h : H)
    (e : x.shift g n = b) : T.obj (x m) ⟶ T.obj b :=
  (T.exists_transport m g x h e).choose

lemma fall_transport (p : m ≤ l) (r : Reach n l g) (h : H)
    (e : x.shift g n = b) :
    T.fall x p ≫ T.transport x m g h e = T.map r h ((x.move r).trans e) :=
  (T.exists_transport m g x h e).choose_spec ..

lemma transport_eq_map (r : Reach n m g) (h : H) (e : x.shift g n = b) :
    T.transport x m g h e = T.map r h ((x.move r).trans e) := by
  simpa only [fall, T.identity, Category.id_comp] using T.fall_transport le_rfl r h e

lemma transport_id (x : F.Pt) (m : DLvl q d) :
    T.transport x m 1 1 (show _ = x m by rw [x.shift_one]) = 𝟙 _ := by
  rw [T.transport_eq_map (.one le_rfl), T.identity]

lemma transport_map {g'' : Away q} {h h' h'' : H}
    {e : x.shift g n = b} {r : Reach l n g'} {c : F.X l}
    {e' : F.move r b = c} {e'' : x.shift g'' l = c}
    (eg : g*g' = g'') (eh : h*h' = h'') :
    T.transport x m g h e ≫ T.map r h' e' = T.transport x m g'' h'' e'' := by
  subst g''
  obtain ⟨i,p,s⟩ := ((eventually_ge_atTop m).and (Reach.eventually n g)).exists
  rw [← cancel_epi (T.fall x p), ← Category.assoc,
      T.fall_transport p s, T.fall_transport p (s.mul r)]
  exact T.comp_eq rfl eh

lemma transport_comp {g'' : Away q} {h h' h'' : H}
    {e : x.shift g l = y l} {e' : y.shift g' n = b} {e'' : x.shift g'' n = b}
    (eq : x.shift g = y) (eg : g*g' = g'') (eh : h*h' = h'') :
    T.transport x m g h e ≫ T.transport y l g' h' e' = T.transport x m g'' h'' e'' := by
  obtain ⟨i,p,s⟩ := ((eventually_ge_atTop l).and (Reach.eventually n g')).exists
  have step : T.transport x m g h (show x.shift g i = y i by rw [eq]) ≫ T.fall y p =
      T.transport x m g h e := T.transport_map (mul_one _) (mul_one _)
  rw [← step, Category.assoc, T.fall_transport p s]
  exact T.transport_map eg eh

instance iso_transport (h : H) (e : x.shift g n = b) :
    IsIso (T.transport x m g h e) := by
  subst b
  have eq : (x.shift g).shift g⁻¹ = x := by
    rw [← Pt.shift_mul, mul_inv_cancel, x.shift_one]
  exact ⟨T.transport (x.shift g) n g⁻¹ h⁻¹
      (show _ = x m by rw [eq]),
    Eq.trans (T.transport_comp rfl (mul_inv_cancel _) (mul_inv_cancel _)) (T.transport_id x m),
    Eq.trans (T.transport_comp eq (inv_mul_cancel _) (inv_mul_cancel _)) (T.transport_id _ _)⟩

/-- Stabilizer action (on the right). -/
def loop (x : F.Pt) (m : DLvl q d) (a : x.stab × H) : T.obj (x m) ⟶ T.obj (x m) :=
  T.transport x m a.1 a.2 (by rw [x.mem_stab.mp a.1.2])

lemma loop_one (x : F.Pt) (m : DLvl q d) : T.loop x m 1 = 𝟙 _ :=
  T.transport_id ..

lemma loop_mul (x : F.Pt) (m : DLvl q d) (a b : x.stab × H) :
    T.loop x m (a*b) = T.loop x m a ≫ T.loop x m b :=
  (T.transport_comp (x.mem_stab.mp a.1.2) rfl rfl).symm

end Family

end Frames

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
