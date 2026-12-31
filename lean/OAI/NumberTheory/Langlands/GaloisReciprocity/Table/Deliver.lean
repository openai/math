module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Office.Stamp
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Long.LongSplit

/-!
# Posting by long windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections Fwd.Delivery
open scoped Ac
variable {A : Arith} [A.Full] {P : PrimePlaces A} {t : Terrain} {L : ℝ} {T : ETape P L}

lemma Letter.Posts.weak {x y : Letter t T} (e : x.Posts y) : x.Weak :=
  Or.inr ⟨e.mobile, y,e.noble,e.dry⟩

namespace Office

open Combinatorics.Langlands

variable (h : Office T) {x y z : Letter t T}
include h

section
variable (i : Page t L) (p : t.good) (j : ℤ)

/-- Window readings in ambient coordinates. -/
abbrev read (x : Letter t T) : Windows (P.place p) (T.T i.w) := x.localCut i p j

lemma slow (w : x.Weak) :
    Slow fun a b => rdist (read i p 0 x a b) ((P.spec p).sp a b (T.T i.w) (x.g i).val) := by
  intro ε hε
  obtain ⟨C,_,f⟩ := h.bill w _ (div_pos (half_pos hε) i.box.val.mass_pos) _
    i.box.val.band.len_pos i.box.val.band.len_le i.box.property
  refine ⟨C * tariff i.w i.box.val, ?_⟩
  intro a b e
  obtain ⟨V,hV⟩ := f i ⟨p,a,b,e⟩ rfl
  have d := hV.discrepancy h.v e.le
  rw [div_mul_cancel₀ _ i.box.val.mass_pos.ne', mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at d
  simp only [read,Letter.localCut,dite_eq_left e]
  exact d

omit h in
lemma contact (c : x.Wet y) {a b} (e : a < b) :
    Disjoint (read i p j x a b) (read i p j y a b) ∧
    read i p j x a b ⊔ read i p j y a b = aperture T i p a b := by
  simp only [read, Letter.localCut, dite_eq_left e, disjoint_iff,
    ← RankUnit.val_inf, ← RankUnit.val_sup,
    (c i _ j).inf_eq_bot, (c i _ j).sup_eq_top]
  exact ⟨rfl,rfl⟩

lemma slides (u : x.Currents) : Slides (read i p j x) :=
  fun _ _ => h.slide_local u i p j

lemma rectified (c : x.Wet y) (u : x.Currents) (v : y.Currents) :
    Rectified (read i p j x) := by
  have := h.v.places.spec (Set.mem_univ p.val)
  exact Slides.rectified (h.slides i p j u) (h.slides i p j v)
    (rectified_spec (P.spec p) (box T i.w i.box)) (fun e => contact i p j c e)

omit h [A.Full] in
lemma mobile (u : x.Moves) : Mobile (P.spec p) (read i p j x) := by
  intro a b c d e k
  have f : c < d := by linarith
  simp only [read,Letter.localCut,dite_eq_left e,dite_eq_left f]
  exact u i p j e f k

lemma mobile_noble (u : x.Moves) (n : y.Noble) : Mobile (P.spec p) (read i p j y) := by
  intro a b c d e k
  have f : c < d := by linarith
  obtain ⟨m,r,u,v,w,_⟩ := mobile i p j u e k
  refine ⟨m,r,u,v,w,?_⟩
  simp only [read,Letter.localCut,dite_eq_left e,dite_eq_left f,h.strict n]
  exact (w _).le

end

lemma specializes (d : x.Posts y) (i : Page t L) (s : Glass t) :
    (x.l i s 0).val = P.sp s.p s.a s.b (T.T i.w) (x.g i).val := by
  have := h.v.places.spec (Set.mem_univ s.p.val)
  have e := (h.rectified i s.p 0 d.wet d.currents (h.currents d.noble)).exact_spec
    (mobile i s.p 0 d.moves) (h.slow i s.p d.weak) s.lt
  simp only [read,Letter.localCut,dite_eq_left s.lt] at e
  exact e.symm

def bright (d : x.Posts y) : Bright t T T.mult where
  toWord := h.word d.weak
  ink := x.ink
  spec := h.for_ink d.wet d.currents (h.currents d.noble) (h.specializes d) d.period

lemma long_split (d : x.Posts y) (k : z.Weak) {p j} (g : x.Splits y z p j)
    (i : Page t L) {a b} (e : a < b) :
    let Z := P.sp p a b (T.T i.w) (z.g i).val
    Z ⊓ x.localCut i p j a b ⊔ Z ⊓ y.localCut i p j a b = Z := by
  have := h.v.places.spec (Set.mem_univ p.val)
  have v := h.currents d.noble
  refine Long.splits (h.rectified i p j d.wet d.currents v)
    (h.rectified i p j (fun i s j => (d.wet i s j).symm) v d.currents) (mobile i p j d.moves)
    (h.mobile_noble i p j d.moves d.noble) (h.slow i p k) (fun e => (contact i p j d.wet e).1)
    ?_ e
  intro a b e
  simp only [read,Letter.localCut,dite_eq_left e]
  exact congrArg RankUnit.val (g i ⟨p,a,b,e⟩ rfl)

lemma splits (d : x.Posts y) (k : z.Weak) {p j} (g : x.Splits y z p j) :
    (x.ink p).Splits (y.ink p) .broad j z.glyph := by
  intro B w a b l _
  dsimp only
  rcases le_or_gt b a with e|e
  · exact h.win_eq e (T.S ..) ..
  have m := h.wet_mono ⟨B,w,l⟩ p a b
  apply m.push_injective
  rw [Mor.push_sup,m.push_inf,m.push_inf,h.push_sp,z.push,x.wet_push h,y.wet_push h]
  exact h.long_split d k g _ e

lemma service (t : Terrain) : Letter.Service (h.atlas t) where
  top := (h.endpoints t).1
  bot := (h.endpoints t).2
  lit := h.litUp
  weak k := ⟨_,h.write k⟩
  sharp d := ⟨h.bright d,h.write d.weak⟩
  splits d k g := ⟨h.bright d,(h.lit d.noble).toBright,h.word k,
    h.write d.weak,h.write (Or.inl d.noble),h.write k,h.splits d k g⟩

end Office

theorem service : ServiceAPI where
  service t v m := ⟨_,Office.service ⟨v,m⟩ t⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
