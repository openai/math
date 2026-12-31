module

public import OAI.NumberTheory.Langlands.TriCat.TriAPI
public import OAI.NumberTheory.Langlands.TriCat.Stable

/-!
# Stable orthogonality

Stable object predicates and their orthogonals. Includes a criterion for
an arrow to be orthogonal to a stable class, in terms of its cone.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory Category Limits
open scoped ZeroObject

variable {C D : TriCat} {S : C → Prop} {X Y Z : C}

lemma Stable.of_susp (hz : S 0)
    (hs : ∀ {X Y}, C.susp X Y → (S Y ↔ S X))
    (hm : ∀ {X Y Z}, C.ext X Y Z → S X → S Z → S Y) : C.Stable S where
  zero := hz
  mid := hm
  left {X Y Z} e y z := by
    obtain ⟨_, s⟩ := C.exists_loop Z
    exact hm (e.rot' s) ((hs s).mp z) y
  right {X Y Z} e x y := by
    obtain ⟨_, s⟩ := C.exists_susp X
    exact hm (e.rot s) y ((hs s).mpr x)

lemma Stable.via_iso (h : C.Stable S) (e : X ≅ Y) (hx : S X) : S Y := by
  have : C.ext X Y 0 := (C.id₁ X).ext.of_iso (Iso.refl _) e (Iso.refl _)
  exact h.mid this hx h.zero

lemma Stable.via_zero (h : C.Stable S) (hz : IsZero X) : S X :=
  h.via_iso ((isZero_zero _).iso hz) h.zero

lemma Stable.comap (h : C.Stable S) {F : D ⥤ C} (hf : Exact F) :
    D.Stable (fun X => S (F.obj X)) :=
  .of_susp (h.via_zero (hf.isZero (isZero_zero _)))
    (fun s => h.susp (s.map hf)) (fun t => h.mid (t.map hf))

lemma stable_zero (C : TriCat) : C.Stable IsZero :=
  .of_susp (isZero_zero _) (fun s => s.isZero_iff) fun e hx hz => by
    obtain ⟨i⟩ := e.iso₁ hz
    exact hx.of_iso i.symm

lemma Stable.congr (h : C.Stable S) {U : C → Prop} (e : ∀ x, S x ↔ U x) :
    C.Stable U := by
  rwa [← show S = U from funext fun x => propext (e x)]

open Opposite

lemma Stable.op (h : C.Stable S) : C.op.Stable (fun x => S x.unop) where
  zero := h.via_zero (isZero_zero _).unop
  mid := by
    rintro _ _ _ ⟨f, g, t⟩ x z
    exact h.mid (show C.tri g.unop f.unop from t).ext z x
  left := by
    rintro _ _ _ ⟨f, g, t⟩ y z
    exact h.right (show C.tri g.unop f.unop from t).ext z y
  right := by
    rintro _ _ _ ⟨f, g, t⟩ x y
    exact h.left (show C.tri g.unop f.unop from t).ext y x

def lorth (C : TriCat) (S : C → Prop) (X : C) : Prop :=
  ∀ Y : C, S Y → ∀ f : X ⟶ Y, f = 0

def rorth (C : TriCat) (S : C → Prop) (X : C) : Prop :=
  ∀ Y : C, S Y → ∀ f : Y ⟶ X, f = 0

lemma Stable.lorth (h : C.Stable S) : C.Stable (C.lorth S) := by
  refine .of_susp (fun _ _ _ => (isZero_zero _).eq_of_src ..) ?_
    (fun t hx hz _ w => t.left (hx _ w) (hz _ w))
  intro X Y s
  constructor
  · intro y W w
    obtain ⟨_, t⟩ := C.exists_susp W
    exact (s.hom_zero t).mp (y _ ((h.susp t).mpr w))
  · intro x W w
    obtain ⟨_, t⟩ := C.exists_loop W
    exact (s.hom_zero t).mpr (x _ ((h.susp t).mp w))

lemma Stable.rorth (h : C.Stable S) : C.Stable (C.rorth S) := by
  refine .of_susp (fun _ _ _ => (isZero_zero _).eq_of_tgt ..) ?_
    (fun t hx hz _ w => t.right (hx _ w) (hz _ w))
  intro X Y s
  constructor
  · intro y W w
    obtain ⟨_, t⟩ := C.exists_susp W
    exact (t.hom_zero s).mp (y _ ((h.susp t).mpr w))
  · intro x W w
    obtain ⟨_, t⟩ := C.exists_loop W
    exact (t.hom_zero s).mpr (x _ ((h.susp t).mp w))

variable {f : X ⟶ Y} {g : Y ⟶ Z}

/-- An object is left-orthogonal iff the following arrow
induces bijections on maps into the class. -/
lemma tri.lorth_iff (t : C.tri f g) (h : C.Stable S) :
    C.lorth S X ↔ ∀ W, S W → Function.Bijective (fun a : Z ⟶ W => g ≫ a) := by
  constructor
  · intro x W w
    obtain ⟨_, _, u⟩ := C.cone g
    have y := (h.lorth.susp (t.susp u)).mpr x
    exact ⟨fun _ _ => u.desc_ext (y _ w), fun b => t.desc (x _ w (f ≫ b))⟩
  · intro hg W w a
    obtain ⟨A, r, tr⟩ := C.fiber a
    obtain ⟨E, i, ti⟩ := C.cone (r ≫ f)
    obtain ⟨u, v, te, e₁, e₂⟩ := tr.oct t ti
    obtain ⟨W', d, td⟩ := C.cone v
    have hd : d = 0 := (hg W' ((h.susp (te.susp td)).mpr w)).1 (show g ≫ d = g ≫ 0 by
      rw [← e₂, assoc, td.comp, comp_zero, comp_zero])
    obtain ⟨p, hp⟩ := te.splits_iff.mpr (td.zero_iff.2.mp hd)
    obtain ⟨q, hq⟩ := (hg W w).2 (i ≫ p)
    rw [← comp_id a, ← hp, ← assoc, ← e₁, assoc, ← hq, ← assoc, t.comp, zero_comp]

lemma tri.rorth_iff (t : C.tri f g) (h : C.Stable S) :
    C.rorth S Z ↔ ∀ W, S W → Function.Bijective (fun a : W ⟶ X => a ≫ f) := by
  constructor
  · intro z W w
    obtain ⟨_, _, u⟩ := C.fiber f
    have y := (h.rorth.susp (u.susp t)).mp z
    exact ⟨fun _ _ => u.lift_ext (y _ w), fun b => t.lift (z _ w (b ≫ g))⟩
  · intro hf W w a
    obtain ⟨A, r, tr⟩ := C.cone a
    obtain ⟨E, i, ti⟩ := C.fiber (g ≫ r)
    obtain ⟨u, v, te, e₁, e₂⟩ := t.coct tr ti
    obtain ⟨W', d, td⟩ := C.fiber u
    have hd : d = 0 := (hf W' ((h.susp (td.susp te)).mp w)).1 (show d ≫ f = 0 ≫ f by
      rw [← e₁, ← assoc, td.comp, zero_comp, zero_comp])
    obtain ⟨p, hp⟩ := te.splits (td.zero_iff.1.mp hd)
    obtain ⟨q, hq⟩ := (hf W w).2 (p ≫ i)
    rw [← id_comp a, ← hp, assoc, ← e₂, ← assoc, ← hq, assoc, t.comp, comp_zero]

lemma tri.lorth_cone (t : C.tri f g) (h : C.Stable S) :
    C.lorth S Z ↔ ∀ W, S W → Function.Bijective (fun a : Y ⟶ W => f ≫ a) := by
  obtain ⟨_, _, u⟩ := C.fiber f
  exact (h.lorth.susp (u.susp t)).trans (u.lorth_iff h)

lemma tri.rorth_fiber (t : C.tri f g) (h : C.Stable S) :
    C.rorth S X ↔ ∀ W, S W → Function.Bijective (fun a : W ⟶ Y => a ≫ g) := by
  obtain ⟨_, _, u⟩ := C.cone g
  exact (h.rorth.susp (t.susp u)).symm.trans (u.rorth_iff h)

/-- Complete a commutative square to cones with control on the next cone.
No condition on unidentified signs of subsequent rotations is needed. -/
lemma tri.compare {X' Y' Z'} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (t : C.tri f g) (t' : C.tri f' g') (u : X ⟶ X') (v : Y ⟶ Y')
    (he : f ≫ v = u ≫ f') :
    ∃ w : Z ⟶ Z', g ≫ w = v ≫ g' ∧
      ∀ (S : C → Prop), C.Stable S →
      ∀ {U V W} {a : X' ⟶ U} {b : Y' ⟶ V} {c : Z' ⟶ W},
        C.tri u a → C.tri v b → C.tri w c → S U → S V → S W := by
  obtain ⟨_, _, tu⟩ := C.cone u
  obtain ⟨_, _, tv⟩ := C.cone v
  obtain ⟨_, _, m⟩ := C.cone (f ≫ v)
  obtain ⟨r, _, tr, er, _⟩ := t.oct tv m
  rw [he] at m
  obtain ⟨_, s, ts, _, es⟩ := tu.oct t' m
  refine ⟨r ≫ s, by rw [← assoc, ← er, assoc, es], ?_⟩
  intro S h U V W a b c ta tb tc hU hV
  obtain ⟨iu, _⟩ := ta.cone_iso tu
  obtain ⟨iv, _⟩ := tb.cone_iso tv
  obtain ⟨_, _, d⟩ := C.cone s
  exact h.mid (tr.oct_ext d tc) (h.via_iso iv hV) ((h.susp (ts.susp d)).mpr (h.via_iso iu hU))

end OAI.NumberTheory.Langlands.TriCat
