module

public import OAI.NumberTheory.Langlands.TriCat.CuffCut
public import Mathlib.Order.Filter.Basic
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Detecting cuffs in tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory Limits Filter

variable {C : TriCat.{0}} {X Y Z W : C} {P : Cuts C} {v : ℝ}
    {p d : X ⟶ X} {q : X ⟶ Y} {a : X ⟶ Z} {b : Z ⟶ X}

namespace CuffPair

lemma align (h : CuffPair p q d) (k : C.tri b q) :
    ∃ (r : Y ⟶ X) (a' : X ⟶ Z), C.tri r a' ∧ a' ≫ b = p ∧ q ≫ r = d := by
  obtain ⟨r, _, a', _, t, l, rfl, rfl⟩ := h
  obtain ⟨i, e⟩ := l.fiber_iso k
  exact ⟨r, a' ≫ i.hom, t.of_iso (.refl _) (.refl _) i,
    by rw [Category.assoc, e], rfl⟩

lemma fiber (h : CuffPair p q d) (k : C.tri b q) (hx : P.Ioc v (v + 1) X) :
    P.Ioc v (v + 1) Z := by
  obtain ⟨_, _, l, _, _⟩ := h.align k
  exact k.ext.cuff_ioc l.ext hx

lemma bd (h : CuffPair p q d) (k : C.tri b q) : b ≫ d = 0 := by
  obtain ⟨_, _, _, _, rfl⟩ := h.align k
  rw [← Category.assoc, k.comp, zero_comp]

lemma tri (h : CuffPair p q d) (k : C.tri b q) (hx : P.Ioc v (v + 1) X)
    {r : Y ⟶ X} (hp : a ≫ b = p) (hd : q ≫ r = d) : C.tri r a := by
  obtain ⟨r', a', l, hp', hd'⟩ := h.align k
  rw [h.chain.cancel hx.1 hx.2 (hd.trans hd'.symm),
    P.lift_ext k (h.chain.low hx.2) hx.1 (hp.trans hp'.symm)]
  exact l

end CuffPair

lemma tri.fiber_lift_iso {r : Y ⟶ X} {c : W ⟶ X}
    (h : C.tri r a) (k : C.tri c a) (hy : P.High v Y) (hz : P.Low (v + 1) Z)
    {f : Y ⟶ W} (hf : f ≫ c = r) : IsIso f := by
  obtain ⟨i, hi⟩ := h.fiber_iso k
  rw [P.lift_ext k hz hy (hf.trans hi.symm)]
  infer_instance

namespace Detect

variable {ι : Type*} {D : TriCat.{0}} (l : Filter ι) (F : ι → C ⥤ D)
    (U : D → Prop)

def Lit (X : C) : Prop := ∀ᶠ i in l, U ((F i).obj X)

structure Sound : Prop where
  exact (i) : Exact (F i)
  zero {X Y : C} : Lit l F U X → Lit l F U Y → ∀ {f : X ⟶ Y},
    (∀ᶠ i in l, (F i).map f = 0) → f = 0
  iso {X Y : C} : Lit l F U X → Lit l F U Y → ∀ {f : X ⟶ Y},
    (∀ᶠ i in l, IsIso ((F i).map f)) → IsIso f

variable {l F} {Q : Cuts D}

lemma Sound.tri (h : Sound l F (Q.Ioc v (v + 1)))
    (hx : Lit l F (Q.Ioc v (v + 1)) X)
    (hz : Lit l F (Q.Ioc v (v + 1)) Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (e : ∀ᶠ i in l, D.tri ((F i).map f) ((F i).map g)) :
    C.tri f g := by
  obtain ⟨W, c, t⟩ := C.fiber g
  have hw : Lit l F (Q.Ioc v (v + 1)) W := by
    filter_upwards [hx, e] with i hi k
    obtain ⟨j, _⟩ := k.fiber_iso (h.exact i t)
    exact ⟨Q.high_iso hi.1 j, Q.low_iso hi.2 j⟩
  have zero : f ≫ g = 0 := by
    apply h.zero hx hz
    filter_upwards [e] with i k
    rw [(F i).map_comp, k.comp]
  obtain ⟨u, hu⟩ := t.lift zero
  have : IsIso u := by
    apply h.iso hx hw
    filter_upwards [e, hx, hz] with i k hi ki
    exact k.fiber_lift_iso (h.exact i t) hi.1 ki.2 (by rw [← (F i).map_comp, hu])
  exact t.of_iso (asIso u).symm (.refl _) (.refl _) (by simp [← hu])

lemma Sound.cuffPair (h : Sound l F (Q.Ioc v (v + 1)))
    (hx : Lit l F (Q.Ioc v (v + 1)) X)
    (e : ∀ᶠ i in l, CuffPair ((F i).map p) ((F i).map q) ((F i).map d)) :
    CuffPair p q d := by
  obtain ⟨Z, b, t⟩ := C.fiber q
  have hy : Lit l F (Q.Ioc v (v + 1)) Y := by
    filter_upwards [e, hx] with i k hi using k.chain.ioc hi
  have hz : Lit l F (Q.Ioc v (v + 1)) Z := by
    filter_upwards [e, hx] with i k hi using k.fiber (h.exact i t) hi
  have pq : p ≫ q = 0 := by
    apply h.zero hx hy
    filter_upwards [e] with i k
    rw [(F i).map_comp, k.cuff.pq]
  have bd : b ≫ d = 0 := by
    apply h.zero hz hx
    filter_upwards [e] with i k
    rw [(F i).map_comp, k.bd (h.exact i t)]
  obtain ⟨a, ha⟩ := t.lift pq
  obtain ⟨r, hr⟩ := t.desc bd
  refine ⟨r, Z, a, b, h.tri hy hz ?_, t, ha, hr⟩
  filter_upwards [e, hx] with i k hi
  exact k.tri (h.exact i t) hi (by rw [← (F i).map_comp, ha]) (by rw [← (F i).map_comp, hr])

end Detect

end OAI.NumberTheory.Langlands.TriCat
