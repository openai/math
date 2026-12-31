module

public import OAI.NumberTheory.Langlands.Price.Distance
public import OAI.NumberTheory.Langlands.PriceSector

/-!
# Basic comparison and uniqueness
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits

variable {C E G : TriCat.{0}} {d e a b p : ℝ}

section Functor

variable {P : Price C} {Q : Price E} {R : Price G}
  {F : C ⥤ E} {H : E ⥤ G}

lemma Strict.trans (h : P.Strict Q F d) (k : Q.Strict R H e) :
    P.Strict R (F ⋙ H) (d+e) :=
  ⟨fun _ _ x => by rw [← sub_sub]; exact k.high (h.high x),
    fun _ _ x => by rw [← add_assoc]; exact k.low (h.low x)⟩

lemma Strict.mono (h : P.Strict Q F d) (le : d ≤ e) : P.Strict Q F e :=
  ⟨fun _ _ x => Q.high_mono (h.high x) (by linarith),
    fun _ _ x => Q.low_mono (h.low x) (by linarith)⟩

lemma Strict.of_iso {F' : C ⥤ E} (h : P.Strict Q F d) (i : F ≅ F') :
    P.Strict Q F' d :=
  ⟨fun _ _ x => Q.high_iso (h.high x) (i.app _),
    fun _ _ x => Q.low_iso (h.low x) (i.app _)⟩

lemma Strict.sends (h : P.Strict Q F d) : P.Sends Q F d := by
  refine ⟨?_, h.low⟩
  intro a X x p hp
  simpa using h.high (x (show p+d < a by linarith))

lemma Sends.strict (h : P.Sends Q F d) (lt : d < e) : P.Strict Q F e :=
  ⟨fun _ _ x => h.ge (P.high_ge x) (by linarith),
    fun _ _ x => Q.low_mono (h.low x) (by linarith)⟩

lemma Sends.trans (h : P.Sends Q F d) (k : Q.Sends R H e) :
    P.Sends R (F ⋙ H) (d+e) :=
  ⟨fun _ _ x => by rw [← sub_sub]; exact k.ge (h.ge x),
    fun _ _ x => by rw [← add_assoc]; exact k.low (h.low x)⟩

lemma Sends.mono (h : P.Sends Q F d) (le : d ≤ e) : P.Sends Q F e := by
  rcases le.lt_or_eq with lt | rfl
  · exact (h.strict lt).sends
  · exact h

lemma Sends.of_iso {F' : C ⥤ E} (h : P.Sends Q F d) (i : F ≅ F') :
    P.Sends Q F' d :=
  ⟨fun _ _ x _ r => Q.high_iso (h.ge x r) (i.app _),
    fun _ _ x => Q.low_iso (h.low x) (i.app _)⟩

lemma Display.refl (P : Price C) : P.Display P (𝟭 C) :=
  ⟨C.exact_id, fun _ => rfl, fun _ _ x => x, fun _ _ x => x⟩

lemma Display.trans (h : P.Display Q F) (k : Q.Display R H) :
    P.Display R (F ⋙ H) :=
  ⟨h.exact.comp k.exact, fun _ => (k.charge _).trans (h.charge _),
    fun _ _ x => k.high (h.high x), fun _ _ x => k.low (h.low x)⟩

lemma Display.of_iso {F' : C ⥤ E} (h : P.Display Q F) (i : F ≅ F') :
    P.Display Q F' :=
  ⟨h.exact.of_iso i,
    fun _ => (Q.Z_iso (i.app _).symm).trans (h.charge _),
    fun _ _ x => Q.high_iso (h.high x) (i.app _),
    fun _ _ x => Q.low_iso (h.low x) (i.app _)⟩

lemma Display.strict (h : P.Display Q F) : P.Strict Q F 0 :=
  ⟨fun _ _ x => by simpa using h.high x, fun _ _ x => by simpa using h.low x⟩

lemma Display.sends (h : P.Display Q F) : P.Sends Q F 0 := h.strict.sends

lemma Strict.display (h : P.Strict Q F 0) (hf : TriCat.Exact F)
    (z : ∀ X, Q.Z (F.obj X) = P.Z X) : P.Display Q F :=
  ⟨hf, z, fun _ _ x => by simpa using h.high x, fun _ _ x => by simpa using h.low x⟩

lemma Display.map_isCut {A X B} (h : P.Display Q F) (t : P.IsCut p A X B) :
    Q.IsCut p (F.obj A) (F.obj X) (F.obj B) :=
  ⟨h.high t.high, h.low t.low, t.ext.map h.exact⟩

end Functor

variable {P Q : Price C} {X : C}

lemma Disp.strict (h : P.Disp Q d) : P.Strict Q (𝟭 C) d := ⟨h.high, h.low⟩

lemma Strict.disp (h : P.Strict Q (𝟭 C) d) : P.Disp Q d := ⟨h.high, h.low⟩

lemma Disp.sends (h : P.Disp Q d) : P.Sends Q (𝟭 C) d := h.strict.sends

lemma Disp.ge (h : P.Disp Q d) (x : P.Ge p X) : Q.Ge (p-d) X := h.sends.ge x

lemma Disp.ioc (h : P.Disp Q d) (x : P.Ioc a b X) : Q.Ioc (a-d) (b+d) X :=
  ⟨h.high x.1, h.low x.2⟩

lemma high_imp_iff_low_imp :
    (∀ X, P.High a X → Q.High b X) ↔ (∀ X, Q.Low b X → P.Low a X) :=
  ⟨fun h _ l => P.low_of_orth (fun _ x => Q.orth (h _ x) l),
    fun h _ x => Q.high_of_orth (fun _ l => P.orth x (h _ l))⟩

lemma disp_of_low (l : ∀ p X, P.Low p X → Q.Low (p+d) X)
    (r : ∀ p X, Q.Low p X → P.Low (p+d) X) : P.Disp Q d :=
  ⟨fun _ _ => high_imp_iff_low_imp.mpr (fun _ x => by simpa using r _ _ x) _,
    fun _ _ => l _ _⟩

lemma disp_of_forall (h : ∀ e > d, P.Disp Q e) : P.Disp Q d := by
  apply disp_of_low <;> intro p X x
  · apply Q.low_of_forall
    intro c hc
    exact Q.low_mono ((h (c-p) (by linarith)).low x) (by linarith)
  · apply P.low_of_forall
    intro c hc
    exact P.low_mono ((h (c-p) (by linarith)).symm.low x) (by linarith)

lemma Sends.disp (h : P.Sends Q (𝟭 C) d) : P.Disp Q d :=
  disp_of_forall fun _ he => (h.strict he).disp

/-- To compare a pair of thresholds within one-turn overlap,
it suffices to exclude an object on opposite sides. -/
lemma Disp.compare_high (h : P.Disp Q d) (overlap : a ≤ b-d+1)
    (cross : ∀ Y, P.High a Y → Q.Low b Y → IsZero Y)
    (x : P.High a X) : Q.High b X := by
  have k := Q.cut b X
  exact k.high_iff.mpr
    (cross _ (P.high_right k.ext x (h.symm.high k.high) overlap) k.low)

lemma Disp.angles_same_cut_one (h : P.Disp Q 1)
    (same : ∀ X, HalfPlane p (P.Z X) → HalfPlane p (Q.Z X))
    (x : P.High p X) : Q.High p X := by
  refine h.compare_high (by linarith) ?_ x
  intro Y u v
  by_contra nz
  have s := same _ (P.hasAngles ⟨u, h.symm.low v⟩ nz)
  have t := Q.hasAngles (a := p-1) ⟨h.high u, by simpa⟩ nz
  exact t.not_add_one (by simpa using s)

/-- If phases are separated from the far boundary of an overlap by
the coarse comparison, it suffices to preserve the sign of the
transverse charge at the given threshold. -/
lemma Disp.same_cut (h : P.Disp Q d) (lt : d < 1)
    (same : ∀ X, (0 < turnIm p (P.Z X) ↔ 0 < turnIm p (Q.Z X))) :
    P.High p X ↔ Q.High p X := by
  constructor
  · refine h.compare_high (by linarith) ?_
    intro Y u v
    by_contra nz
    have s := (same _).mp
      (P.turnIm_pos (b := p+d) (by linarith) ⟨u, h.symm.low v⟩ nz)
    exact (Q.turnIm_nonpos ⟨(h.mono lt.le).high u, v⟩).not_gt s
  · refine h.symm.compare_high (by linarith) ?_
    intro Y u v
    by_contra nz
    have s := (same _).mpr
      (Q.turnIm_pos (b := p+d) (by linarith) ⟨u, h.low v⟩ nz)
    exact (P.turnIm_nonpos ⟨(h.mono lt.le).symm.high u, v⟩).not_gt s

lemma low_congr (h : ∀ X, P.High a X ↔ Q.High b X) :
    P.Low a X ↔ Q.Low b X :=
  ⟨high_imp_iff_low_imp.mp (fun _ => (h _).mpr) _,
    high_imp_iff_low_imp.mp (fun _ => (h _).mp) _⟩

lemma ext_high (h : ∀ p X, P.High p X ↔ Q.High p X) (z : P.Z = Q.Z) :
    P = Q :=
  Price.ext (by ext; exact h ..)
    (by ext p; exact low_congr (h p)) z

/-- Uniqueness up to displacement one (vertices:compare). -/
lemma Disp.eq_one (h : P.Disp Q 1) (z : P.Z = Q.Z) : P = Q :=
  ext_high (fun _ _ =>
    ⟨h.angles_same_cut_one (by rw [z]; simp),
      h.symm.angles_same_cut_one (by rw [z]; simp)⟩) z

lemma Disp.eq (h : P.Disp Q d) (hd : d ≤ 1) (z : P.Z = Q.Z) : P = Q :=
  (h.mono hd).eq_one z

end OAI.NumberTheory.Langlands.Price
