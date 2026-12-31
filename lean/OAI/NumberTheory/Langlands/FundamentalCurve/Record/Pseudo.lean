module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.RecordTransport
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo

/-!
# Record coherence implies pseudofunctoriality
-/
noncomputable section


@[expose] public section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record

open Chart

variable {k : Type} [CommRing k] {κ : Cardinal.{0}}
  {X Y Z W : Chart κ (Aff k)}

namespace TransportOne

variable {s : Map X Y} (T : TransportOne s) {a b : X.model.Test}

/-- Comparison between two placements of a test. -/
def cmp (A B : Choice s a) : A.out ⟶ B.out := T.send A B (𝟙 a)

@[simp] theorem base_cmp (A B : Choice s a) :
    baseMap (T.cmp A B) = 𝟙 a.base := (T.base_send ..).trans (baseMap_id a)

@[simp] theorem cmp_self (A : Choice s a) : T.cmp A A = 𝟙 _ := T.send_id _

theorem cmp_trans (A B C : Choice s a) : T.cmp A B ≫ T.cmp B C = T.cmp A C := by
  rw [cmp, cmp, T.send_comp, Category.id_comp]; rfl

instance (A B : Choice s a) : IsIso (T.cmp A B) :=
  ⟨T.cmp B A, by rw [cmp_trans, cmp_self], by rw [cmp_trans, cmp_self]⟩

theorem cmp_naturality (A A' : Choice s a) (B B' : Choice s b) (f : a ⟶ b) :
    T.send A B f ≫ T.cmp B B' = T.cmp A A' ≫ T.send A' B' f := by
  rw [cmp, T.send_comp, cmp, T.send_comp, Category.id_comp, Category.comp_id]

end TransportOne

namespace Transport

variable (T : Transport k κ) {s : Map X Y} {t : Map Y Z} {u : Map X Z}

abbrev push (s : Map X Y) := (T.one s).push

/-- Two-stage choice. -/
def two (h : Comp s t u) (a : X.model.Test) : Choice u a :=
  .composite h ((T.one s).place a) ((T.one t).place _)

/-- The unitor. -/
def unitor {s : Map X X} (e : s = X.refl) (a : X.model.Test) :
    (T.push s).obj a ⟶ a :=
  (T.one s).cmp ((T.one s).place a) (.unit e a)

/-- The compositor. -/
def compositor (h : Comp s t u) (a : X.model.Test) :
    (T.push u).obj a ⟶ (T.push t).obj ((T.push s).obj a) :=
  (T.one u).cmp ((T.one u).place a) (T.two h a)

theorem base_unitor {s : Map X X} (e : s = X.refl) (a : X.model.Test) :
    baseMap (T.unitor e a) = 𝟙 a.base :=
  (T.one s).base_cmp _ _

theorem base_compositor (h : Comp s t u) (a : X.model.Test) :
    baseMap (T.compositor h a) = 𝟙 a.base :=
  (T.one u).base_cmp _ _

instance {s : Map X X} (e : s = X.refl) (a : X.model.Test) :
    IsIso (T.unitor e a) :=
  inferInstanceAs (IsIso ((T.one s).cmp ((T.one s).place a) (.unit e a)))

instance (h : Comp s t u) (a : X.model.Test) :
    IsIso (T.compositor h a) :=
  inferInstanceAs (IsIso ((T.one u).cmp ((T.one u).place a) (T.two h a)))

theorem unitor_nat {s : Map X X} (e : s = X.refl) {a b} (f : a ⟶ b) :
    (T.push s).map f ≫ T.unitor e b = T.unitor e a ≫ f := by
  have := (T.one s).cmp_naturality ((T.one s).place a) (.unit e a)
    ((T.one s).place b) (.unit e b) f
  rw [T.unit] at this
  exact this

theorem compositor_nat (h : Comp s t u) {a b} (f : a ⟶ b) :
    (T.push u).map f ≫ T.compositor h b =
      T.compositor h a ≫ (T.push t).map ((T.push s).map f) := by
  have := (T.one u).cmp_naturality ((T.one u).place a) (T.two h a)
    ((T.one u).place b) (T.two h b) f
  unfold two at this
  rw [T.compose] at this
  exact this

/-- Changing the first placement. -/
theorem comp_first (h : Comp s t u) {a} (A' : Choice s a) :
    T.compositor h a ≫ (T.push t).map ((T.one s).cmp ((T.one s).place a) A') =
      (T.one u).cmp ((T.one u).place a) (.composite h A' ((T.one t).place _)) := by
  have e : (T.one u).cmp (T.two h a) (.composite h A' ((T.one t).place _)) =
      (T.push t).map ((T.one s).cmp ((T.one s).place a) A') :=
    T.compose _ _ _ _ _ _
  exact (congrArg (fun f => T.compositor h a ≫ f) e.symm).trans
    ((T.one u).cmp_trans _ _ _)

/-- Changing the second placement. -/
theorem comp_second (h : Comp s t u) {a} (B' : Choice t ((T.one s).place a).out) :
    T.compositor h a ≫ (T.one t).cmp ((T.one t).place _) B' =
      (T.one u).cmp ((T.one u).place a) (.composite h ((T.one s).place a) B') := by
  let A := (T.one s).place a
  have e : (T.one u).cmp (T.two h a) (.composite h A B') =
      (T.one t).cmp ((T.one t).place _) B' := by
    unfold TransportOne.cmp two
    rw [T.compose, (T.one s).send_id]
  exact (congrArg (fun f => T.compositor h a ≫ f) e.symm).trans
    ((T.one u).cmp_trans _ _ _)

theorem unit_left {v : Map X X} (e : v = X.refl) (h : Comp v s s)
    (a : X.model.Test) :
    T.compositor h a ≫ (T.push s).map (T.unitor e a) = 𝟙 _ :=
  (T.comp_first h (.unit e a)).trans ((T.one s).cmp_self _)

theorem unit_right {v : Map Y Y} (e : v = Y.refl) (h : Comp s v s)
    (a : X.model.Test) :
    T.compositor h a ≫ T.unitor e _ = 𝟙 _ :=
  (T.comp_second h (a := a) (.unit e _)).trans ((T.one s).cmp_self _)

theorem assoc {v : Map Z W} {w : Map Y W} {p : Map X W}
    (hst : Comp s t u) (htv : Comp t v w) (hl : Comp u v p) (hr : Comp s w p)
    (a : X.model.Test) :
    T.compositor hl a ≫ (T.push v).map (T.compositor hst a) =
      T.compositor hr a ≫ T.compositor htv _ :=
  (T.comp_first hl (T.two hst a)).trans
    (T.comp_second hr (a := a) (T.two htv _)).symm

end Transport

namespace System

universe v u
variable {C : Type u} [Category.{v} C]
variable (S : System κ (Aff k) C) (T : Transport k κ)

theorem comp_of_eq {i j l : C} {f : i ⟶ j} {g : j ⟶ l} {h} (e : f ≫ g = h) :
    Comp (S.map f) (S.map g) (S.map h) :=
  e ▸ S.comp _ _

/-- A record system induces a pseudofunctor of prestack presentations. -/
@[implicit_reducible] def pseudo : Pseudo k C where
  obj i := (S.chart i).model
  map f := T.push (S.map f)
  unit := T.unitor (S.map_id _)
  mult := fun _ _ _ e => T.compositor (S.comp_of_eq e)
  unit_base := fun _ => T.base_unitor _ _
  mult_base := fun _ _ _ _ _ => T.base_compositor _ _
  unit_iso := fun _ => inferInstance
  mult_iso := fun _ _ _ _ _ => inferInstance
  unit_nat := fun _ => T.unitor_nat _ _
  mult_nat := fun _ _ _ _ _ _ _ => T.compositor_nat _ _
  unit_left := fun _ _ => T.unit_left _ _ _
  unit_right := fun _ _ => T.unit_right _ _ _
  assoc := fun _ _ _ _ _ _ _ _ _ _ _ => T.assoc _ _ _ _ _

instance (i : C) : IsPrest ((S.pseudo T).obj i) :=
  inferInstanceAs (IsPrest (S.chart i).model)

end System
end OAI.NumberTheory.Langlands.FundamentalCurve.Record
