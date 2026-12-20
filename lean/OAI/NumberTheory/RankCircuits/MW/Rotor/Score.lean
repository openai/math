/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Eval
public import OAI.NumberTheory.RankCircuits.MW.Desk.Copy
public import OAI.NumberTheory.RankCircuits.MW.Mill.Decode

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

namespace Pack
variable {R} (P : R.Pack)
open Book Stage Tariff

abbrev Space := Πₕ _ : P.Word, S.V

local instance : S.k.roof.r.Small P.Word :=
  ⟨inferInstance,by change C.z.r.Mod _; trop only [P.small]⟩

def source : S.D.book.Label P.Space := (S.base.copies P.Word).tag

theorem mass : C.G.res (hcard P.Word) ≼ₐ[S.D.r] 1 := by rtrop only [P.small]

theorem width : S.D.book.len (⊤ : P.Space.Sub) = P.W := by
  unfold Book.len W
  rw [Sub.dim_top,dim_pi (fun _ : P.Word => S.V)]
  change _ / S.D.unit = _
  rw [div_eq_iff S.D.unit_pos.ne']
  rw [S.dim]
  exact Scale.sum_const (I:=P.Word) S.D.unit

theorem source_top : P.source.d ⊤ =ₐ[S.D.r] 0 := by
  apply S.base.cost_copies P.Word P.mass
  simpa using S.rate ⊤

def single (q : P.Word) : S.V ⟶ₕ P.Space := Hom.single (fun _ => S.V) q

theorem source_arrow {f : P.Space ⟶ₕ S.V} {D}
    (h : ∀ q, (baseLabel S).Arrow (S.label D) (f.comp (P.single q))) :
    P.source.Arrow (S.label D) f := by
  refine S.base.flow_copies P.Word P.mass rfl (S.adel D) f ?_
  intro q
  rw [← S.adel_zero]
  exact h q

variable (x : C.Loop)

def score (z : Ink) (s : P.Sheet) : P.Space ⟶ₕ S.V := Hom.copi (P.note x z s)

@[legal] theorem legal_score : Legal P.score := by unfold score; legal

theorem coordinate (z s q) :
    (P.score x z s).comp (P.single q) = P.note x z s q :=
  Hom.copi_comp_single (by legal)


variable {z : Ink}

theorem score_arrow (m : R.Mark z) (s) :
    P.source.Arrow (Rotor.label S z) (P.score x z s) := by
  apply source_arrow
  intro q
  rw [coordinate]
  exact Sign.send S.modest_zero m.fund.modest (spare_post S)
    (by rw [sub_zero]; exact P.eval_sign x m s q)

def half (z : Ink) (b : Bool) (i : P.Word) := P.score x z (P.wing b i)

@[legal] theorem legal_half (z b) : Legal (P.half x z b) := by unfold half; legal

theorem extracts (m : R.Mark z) (b q) :
    Extracts (P.half x z b) q (P.pitch x z b q) (fun i => P.tune (P.wing b i) q) := by
  classical
  exact extracts_copi _ _ _ _ (P.chord x m b q)

theorem separates {D : P.Space.Sub}
    (zero : ∀ s, (P.score x 0 s).image D ≤ ⊥) :
    D = ⊥ := by
  apply S.D.book.separates_of_coeff (f:=P.half x 0 false) _ (fun _ => zero _)
  intro q; exact ⟨_,_,by legal,P.extracts x R.mark_zero false q⟩

theorem decode {U} (u : (baseLabel S).Cheap U) (m : R.Mark z) (b) :
    S.D.book.Decodes S.D.r (P.half x z b) U
      (fun i => (P.pitch x z b i).preimage U) := by
  apply S.D.book.decodes_of_coeff P.mass
  intro q
  refine ⟨_,by legal,P.extracts x m b q,fun i => ?_⟩
  have l := scalar_leak (P.coeff_lite (P.wing b i) q) u
  unfold tune
  change _ ≤ₐ[S.D.r] 0
  trop -triggers only [l]

theorem decode_core {U} (u : (baseLabel S).Cheap U) :
    S.D.book.Decodes S.D.r (P.half x 0 false) U (fun _ => U) := by
  simpa [show (1 : S.V.Aut).hom.preimage U = U by ext; simp] using P.decode x u R.mark_zero false

theorem decode_record {V} (v : R.Token x z V) (b) :
    S.D.book.Decodes R.B (P.half x z b) V (fun _ => refCut S x z V) := by
  apply (P.decode x v.cheap v.mark b).enlarge (by rtrop)
  intro q
  have l := (v.pull (P.letter_ratio v.mark b q) (P.letter_quiet x v.mark b q)).leak
  unfold pitch
  trop -triggers only [l]

theorem probe {U V} (u : (baseLabel S).Cheap U) (v : R.Token x z V)
    (D : P.Space.Sub) (d : ∀ s, (P.score x 0 s).image D ≤ U) :
    S.D.book.leak U (refCut S x z V) - S.D.book.len U + S.D.book.len D / P.W ≤ₐ[R.B]
      avg (fun s => S.D.book.leak D ((P.score x z s).preimage V)) := by
  have dc := (P.decode_core x u).enlarge (Q:=fun _ => U) (t:=R.B) (by rtrop) (by
    intro; simp [Book.leak]; trop)
  have e := fun b => Decodes.probe _ _ dc (P.decode_record x v b) D (fun _ => d _)
  rw [P.avg_wing _ (by legal)]
  unfold half at e
  unfold W
  trop -triggers only [e false,e true]

open Tally

def meter : Levy S.V where
  rate U := R.p * avg (fun i => S.D.book.leak ((P.pitch x 0 true i).image U) U)
  legal_rate := by legal
  nn U := by
    refine mul_nonneg R.pos.le ?_
    focus_sum; intro; exact S.D.book.leak_nn ..
  bot := by simp [Book.leak]
  top := by simp [Book.leak]

theorem meter_bound {U} (u : (baseLabel S).Cheap U)
    (D : P.Space.Sub) (d : ∀ s, (P.score x 0 s).image D ≤ U) :
    (P.meter x).rate U ≤ₐ[S.D.r] R.p * S.D.book.len U - S.D.book.len D / P.T := by
  let a := avg (fun i => S.D.book.leak ((P.pitch x 0 true i).image U) U)
  let b := S.D.book.len U - S.D.book.len D / P.W
  have l : a ≤ₐ[S.D.r] b :=
    Decodes.energy _ (by legal) (P.decode_core x u) (P.decode x u R.mark_zero true)
      D (fun _ => d _) (fun _ => d _)
  have e : R.p*b = R.p * S.D.book.len U - S.D.book.len D / P.T := by
    unfold b T; field_simp [R.pos.ne',P.W_pos.ne']
  rw [←e]
  change R.p * a ≤ₐ[S.D.r] R.p * b
  xtrop -triggers only [l,R.high,R.p*(b-a)]

theorem meter_reads (F : S.V.Flag) :
    (P.meter x).cost F = avg (fun i => R.energy x (P.test i) F) := by
  unfold Levy.cost Rotor.energy Cabinet.fee
  layer t
  unfold meter
  dsimp only
  focus_sum
  intro i
  have e : (P.pitch x 0 true i).hom = C.listen S.s (C.probe x (P.test i)) := by
    rw [pitch,P.letter_probe,(C.works_probe x (P.blue i)).sound S.live]
  rw [← e,S.dim]
  simp only [Book.leak,Flag.cut_zero]
  split <;> simp [show S.D.book.unit = S.D.unit from rfl]

theorem redeem (F : S.V.Flag) :
    ∃ e : Test C.E, Blue e ∧ R.energy x e F ≤ (P.meter x).cost F := by
  rw [meter_reads]
  obtain ⟨i,_,l,_⟩ := avg_range (f:=fun i => R.energy x (P.test i) F) (by legal)
  exact ⟨_,P.blue i,l⟩
