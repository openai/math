module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Splice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Ad
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeFilm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Mixes.Mixer
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeShuffle

/-!
# Heat profiles across offer choices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

open MeasureTheory
variable {X Y : C} {s : Sheet S X} {t : Sheet S Y} {x : M.Probe s.slot} {H : S.Horizons}
variable {a b : Sb X} {c d : Sb Y}

def increment (s : Sheet S X) (x : M.Probe s.slot) (a b : Sb X) :=
  M.eval (s.g b - s.g a) (M.square x)

lemma Ad.inc (p : Ad H s x) (ha : s.reg a) (hb : s.reg b) :
    p.office.d b - p.office.d a = increment s x a b := by
  rw [increment,M.sub_eval,p.agree ha,p.agree hb,LinearMap.sub_apply]

lemma Ad.film (hs : Board s) (p q : Ad H s x) (ha : s.reg a) (hb : s.reg b) (h : a ≤ b)
    {A B} (ea : s.inc.push a = A) (eb : s.inc.push b = B) (k : A ≤ B) :
    ∃ qa qb, let d := q.deg.slice k qa qb
      d.total = increment s x a b ∧ (p.office.cell h).Film d.hn.law := by
  subst A B
  refine ⟨q.admits ha,q.admits hb,?_⟩
  intro d
  obtain ⟨f,l,_⟩ := q.link hs h rfl rfl k
  have film := (l.film (q.admits hb)).mpr
    ((Office.sells q.deg).cell k (q.admits ha) (q.admits hb)).film
  constructor
  · rw [← q.inc ha hb]; exact Degree.total_slice ..
  · have m := p.multiple hs q ha hb h
    exact ⟨film.size,film.integrable,by rw [m.total,mul_one]; exact film.total,
      by rw [m.fuel zero_le_one]; simpa using film.price⟩

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

variable (hs : Board s) (ht : Board t) (ha : s.reg a) (hb : s.reg b)
    (hc : t.reg c) (hd : t.reg d) (h : a ≤ b) (k : c ≤ d) {y : M.Probe t.slot}
include hs ht ha hb hc hd h k

omit [LengthComplete C] in
lemma increment_face (x y) :
    increment (s.tensor t) (Sum.elim x y) (face a b c d) (b.tensor d) =
      increment s x a b * (rk d - rk c) + increment t y c d * (rk b - rk a) := by
  erw [increment,hs.diffFace ht ha hb hc hd h k]
  erw [eval_block]
  simp only [M.smul_eval,LinearMap.smul_apply,smul_eq_mul]
  rw [mul_comm (rk d - _),mul_comm (rk b - _)]
  rfl

lemma filmStrip {z : M.Probe (s.slot ⊕ t.slot)} (r : Ad H (s.tensor t) z)
    (e : face a b c d ≤ b.tensor d) (f : strip a b c ≤ strip a b d) (μ) :
    (r.office.cell e).Film μ ↔ (r.office.cell f).Film μ := by
  have d₀ := bFace ha hb hc hd
  have d₁ := bTensor hb hd
  have d₂ := bStrip ht ha hb hc
  have d₃ := bStrip ht ha hb hd
  have tot : r.office.d (strip a b d) - r.office.d (strip a b c) =
      r.office.d (b.tensor d) - r.office.d (face a b c d) := by
    erw [r.inc d₂ d₃,r.inc d₀ d₁,increment,ht.stripFace ha hb hc hd h k]
    rfl
  obtain ⟨_,l,_⟩ := Office.shuffle (r.good (hs.tensor ht)) e f
    (r.admits d₁) (r.admits d₂) (infStrip h k) (supStrip a b k) tot
  exact l.film (r.admits d₁)

lemma filmConvolution (mix : Mixes H) (p : Ad H s x) (q : Ad H t y)
    (r : Ad H (s.tensor t) (Sum.elim x y))
    {C D} (ec : C = strip a b c) (ed : D = strip a b d) (f : C ≤ D) :
    ∃ μ ν, (p.office.cell h).Film μ ∧ (q.office.cell k).Film ν ∧
      (r.office.cell f).Film (μ ∗ ν) := by
  subst C D
  obtain ⟨P,Q,R,hP,hQ,hR,v⟩ := mix s.w t.w s.E t.E x y
  let l := s.inc.push_mono h
  let m := t.inc.push_mono k
  have e : face a b c d ≤ b.tensor d :=
    sup_le (Sb.tensor_mono h le_rfl) (Sb.tensor_mono le_rfl k)
  have g : (s.tensor t).inc.push (face a b c d) =
      S.rect (s.inc.push a) (t.inc.push d) ⊔ S.rect (s.inc.push b) (t.inc.push c) := by
    rw [face,Mor.push_sup,pushBoard,pushBoard]
    rfl
  have u := pushBoard s t b d
  let n := g.ge.trans (((s.tensor t).inc.push_mono e).trans u.le)
  obtain ⟨ia,ib,i,F⟩ := Ad.film hs p ⟨P,hP⟩ ha hb h rfl rfl l
  obtain ⟨ja,jb,j,G⟩ := Ad.film ht q ⟨Q,hQ⟩ hc hd k rfl rfl m
  obtain ⟨wa,wb,w,W⟩ := Ad.film (hs.tensor ht) r ⟨R,hR⟩
    (bFace ha hb hc hd) (bTensor hb hd) e g u n

  have eq := v ha hb hc hd l m n ia ib ja jb wa wb (by
    erw [w,i,j,hs.rkPush,hs.rkPush,ht.rkPush,ht.rkPush]
    exact increment_face hs ht ha hb hc hd h k x y)
  refine ⟨_,_,F,G,(filmStrip hs ht ha hb hc hd h k r e f _).mp ?_⟩
  erw [← eq]
  exact W

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
