module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Socket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Micro
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Tab

/-!
# Saturated box inside a cell
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

namespace Tab
variable {C : Ac} [Abel C] {X Y Z W : C}

def plus (a : Tab X Y) (b : Tab Z W) : Tab (bip X Z) (bip Y W) :=
  ⟨bip a.T b.T,bip.map a.f b.f,bip.map a.g b.g⟩

omit [Serre.Available.{0}] in
lemma plus_rel (a : Tab X Y) (b : Tab Z W) :
    (a.plus b).rel = a.rel.prod b.rel := by
  ext x y
  rw [RelA.prod_rel,holds,holds,holds]
  dsimp only [plus]
  constructor
  · rintro ⟨m,rfl,rfl⟩
    exact ⟨⟨bip.fst.act m,by simp,by simp⟩,⟨bip.snd.act m,by simp,by simp⟩⟩
  · rintro ⟨⟨m,h,k⟩,⟨n,i,j⟩⟩
    refine ⟨bip.pair m n,?_,?_⟩ <;> simp_all

end Tab
namespace Dialect

open Micro Socket

variable (t : Dialect U D) {X Y S : Raw U R}

/-- Witness shape:

  T --f--> X --u--> S (composite clear)
  |g
  J --j--> Y
-/
def Stud (p : Socket S) (q : Socket Y) (L : t.A.Form S) (M : t.A.Form Y)
    (u : Mor X S) (a : Tab X Y) : Prop :=
  ∃ (J : Raw U R) (W : t.A.Form J) (g : Mor a.T J) (j : Mor J Y)
    (s : Socket a.T) (r : Socket J),
    g ≫ₐ j = a.g ∧
    s.Clean p (a.f ≫ₐ u) ∧ s.Clean r g ∧ r.Clean q j ∧
    Spans L W (a.f ≫ₐ u) g ∧ Spans M W j (aid J) ∧ W.deg = 0

variable {t} {p : Socket S} {q : Socket Y} {L : t.A.Form S} {M : t.A.Form Y}
  {u : Mor X S} {a : Tab X Y}

namespace Stud

variable {X' Y' S' : Raw U R}
variable {p' : Socket S'} {q' : Socket Y'} {L' : t.A.Form S'} {M' : t.A.Form Y'}
  {u' : Mor X' S'} {a' : Tab X' Y'}

lemma reframe (h : t.Stud p q L M u a) (e : IsoA S S') (k : p.Clean p' e.hom) :
    t.Stud p' q (L.reframe e) M (u ≫ₐ e.hom) a := by
  obtain ⟨J,W,g,j,s,r,eq,cf,cg,cj,l,m,z⟩ := h
  refine ⟨J,W,g,j,s,r,eq,?_,cg,cj,?_,m,z⟩
  · rw [← Mor.seq_assoc]; exact cf.seq k
  · rw [← Mor.seq_assoc]; exact l.reframe e

lemma tensor (h : t.Stud p q L M u a) (k : t.Stud p' q' L' M' u' a') :
    t.Stud (p.tensor p') (q.tensor q') (L.tensor L') (M.tensor M')
      (u ⊗ₐ u') (a.tensor a') := by
  obtain ⟨J,W,g,j,s,r,eq,cf,cg,cj,l,m,z⟩ := h
  obtain ⟨J',W',g',j',s',r',eq',cf',cg',cj',l',m',z'⟩ := k
  have e : (a.tensor a').f ≫ₐ (u ⊗ₐ u') = (a.f ≫ₐ u) ⊗ₐ (a'.f ≫ₐ u') :=
    tMap_seq_tMap ..
  refine ⟨_,W.tensor W',g ⊗ₐ g',j ⊗ₐ j',s.tensor s',r.tensor r',
    ?_,?_,cg.tensor cg',cj.tensor cj',?_,?_,?_⟩
  · dsimp only [Tab.tensor]
    rw [tMap_seq_tMap,eq,eq']
  · rw [e]; exact cf.tensor cf'
  · rw [e]; exact l.tensor l'
  · have v := m.tensor m'
    erw [tMap_aid] at v
    exact v
  · rw [Form.deg_tensor,z,z',zero_mul,mul_zero,add_zero]

lemma plus (h : t.Stud p q L M u a) (k : t.Stud p' q' L' M' u' a') :
    t.Stud (p.plus p') (q.plus q') (L.bip L') (M.bip M')
      (bip.map u u') (a.plus a') := by
  obtain ⟨J,W,g,j,s,r,eq,cf,cg,cj,l,m,z⟩ := h
  obtain ⟨J',W',g',j',s',r',eq',cf',cg',cj',l',m',z'⟩ := k
  have e : (a.plus a').f ≫ₐ bip.map u u' = bip.map (a.f ≫ₐ u) (a'.f ≫ₐ u') :=
    bip.map_seq_map ..
  refine ⟨_,W.bip W',bip.map g g',bip.map j j',s.plus s',r.plus r',
    ?_,?_,cg.bip cg',cj.bip cj',?_,?_,?_⟩
  · dsimp only [Tab.plus]
    rw [bip.map_seq_map,eq,eq']
  · rw [e]; exact cf.bip cf'
  · rw [e]; exact l.bip l'
  · have v := m.bip m'
    erw [bip.map_aid] at v
    exact v
  · rw [Form.deg_bip,z,z',add_zero]

variable (h : t.Stud p q L M u a)
include h

lemma white_range : q.White a.rel.range := by
  obtain ⟨_,_,g,j,s,_,eq,_,cg,cj,_⟩ := h
  rw [Tab.range,← eq,← Mor.push_top]
  exact (cg.seq cj).push s.top

omit h [R.NeutralTensor] in
private lemma tab_pull (K : Sb Y) : u.push (a.rel.pull K) = (a.f ≫ₐ u).push (a.g.pull K) := by
  simp [Tab.rel,RelA.pull,RelA.seq_push,Mor.seq_push]
  rw [← RelA.pull]; simp

lemma payouts : M.d a.rel.range = 0 ∧ ∀ K : Sb Y,
    M.d (K ⊓ a.rel.range) =
      L.d (u.push (a.rel.pull K)) - L.d (u.push (a.rel.pull ⊥)) := by
  obtain ⟨J,W,g,j,s,r,eq,cf,cg,cj,l,m,z⟩ := h
  have e : a.rel.range = j.range := by
    rw [Tab.range,← eq,Mor.range_seq,l.right.range,Mor.push_top]
  have k (K) :
      u.push (a.rel.pull K) = (a.f ≫ₐ u).push (g.pull (j.pull K)) := by
    rw [tab_pull,← Mor.seq_pull,eq]
  constructor
  · rw [e,← Mor.push_top]
    erw [m.price_push,Form.d_top,z,EReal.coe_zero]
  · intro K
    rw [k,k,Mor.pull_bot j,m.left.ker,e,← Mor.push_pull]
    erw [m.price_push,l.price]

lemma clear (K : Sb Y) : q.White (K ⊓ a.rel.range) ↔ p.White (u.push (a.rel.pull K)) := by
  obtain ⟨J,W,g,j,s,r,eq,cf,cg,cj,l,m,z⟩ := h
  rw [tab_pull,Tab.range,← Mor.push_pull]
  have f : s.Clean q a.g := eq ▸ cg.seq cj
  constructor
  · intro white
    have y := f.pull white
    rw [Mor.push_pull,Mor.pull_inf,Mor.pull_range,inf_top_eq] at y
    exact cf.push y
  · intro white
    have y := cf.pull white
    rw [l.left.pull_push] at y
    exact f.push y

end Stud

lemma dead_deg (M : t.A.Form 0) : M.deg = 0 := by
  have e : (⊤ : Sb (0 : Raw U R)) = ⊥ := by
    ext x; rw [Subsingleton.elim x 0]; simp
  have h : (M.deg : EReal) = 0 := by erw [← M.d_top,e,M.d_bot]
  exact_mod_cast h

private lemma dead_spans (L : t.A.Form S) (M : t.A.Form 0)
    (i : Mor (0 : Raw U R) S) (g : Mor (0 : Raw U R) 0) : Spans L M i g := by
  have hi : i.Monic := fun _ _ _ => Subsingleton.elim ..
  have hg : g.Epic := fun _ => ⟨0, Subsingleton.elim ..⟩
  refine ⟨hi,hg,?_⟩
  have re : (Sq.span i g hi hg).rel = ⊥ := by
    change (bip.lift i g).range = _
    rw [(IsZeroA.zero _).eq_from (bip.lift i g),Mor.range_zero]
  have high : (Sq.span i g hi hg).hi = ⊥ := by rw [Sq.span_hi,(IsZeroA.zero _).eq_from i,Mor.range_zero]
  have low := bot_unique ((Sq.span i g hi hg).lo_le_hi.trans high.le)
  constructor
  · erw [re,Form.d_bot]
    simp
  · erw [re,high,Form.d_bot,Form.d_bot]
  · erw [re,low,Form.d_bot,Form.d_bot,Form.d_top,dead_deg,EReal.coe_zero,add_zero]

lemma dead (p : Socket S) (q : Socket (0 : Raw U R)) (L : t.A.Form S)
    (M : t.A.Form 0) (u : Mor 0 S) : t.Stud p q L M u ⟨0,0,0⟩ :=
  ⟨_,M,0,0,q,q,Mor.zero_seq .., by dsimp; rw [Mor.zero_seq]; exact q.zero p,
    q.zero q,q.zero q,dead_spans ..,dead_spans ..,dead_deg _⟩

end Dialect

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
