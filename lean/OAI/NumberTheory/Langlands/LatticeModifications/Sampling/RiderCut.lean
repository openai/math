module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.TestDesk

/-! # A rider and the cuts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}

namespace Rider
omit [MulAction R.JAll X]

variable {p : Face H} (x : Rider W ct ℓ p)

def sight := p.sight x.lift

lemma one (i) : x.sight i ≤ 1 := F.lustre.le_one _

def Sees (t : Fin d → ℝ) : Prop := ∀ i, x.sight i ≤ Real.exp (-t i)

def Sharp (t : Fin d → ℝ) : Prop := ∀ i, x.sight i = Real.exp (-t i)

lemma sees {j t} (ht : N.Level j t)
    (h : ∀ i : Fin d, i.val < j → x.sight i ≤ Real.exp (-t i)) : x.Sees t := by
  intro i
  rcases lt_or_ge i.val j with l|l
  · exact h i l
  rw [ht.zero l,neg_zero,Real.exp_zero]; exact x.one i

def glimpse (hp : p ∈ B) : Glimpse B ct W ℓ :=
  ⟨_,_,_,x.has,_,p,hp,_,x.eq,rfl⟩

lemma residue : p.point (x.lift ≫ F.red) = Y.spIncl.app x.root.pt := by
  change Y.space.map _ _ = _
  rw [Y.space.map_comp]
  change Y.space.map _ (p.point _) = _
  rw [x.eq]
  exact ct.red ..

def Marked (j : ℕ) : Prop := point x.root.pt ⊥ ∈ (H.step j).set


lemma toFace (q : Face H) (hr : ptMap Y.spIncl (point x.root.pt ⊥) ∈ q.range) :
    ∃ y : Rider W ct ℓ q, y.site = x.site ∧ y.root = x.root := by
  rw [root,ptMap_point,←ct.red, point_map, primeMap_red] at hr
  obtain ⟨f,e⟩ := q.lifts F.ball_vClosed _ hr
  exact ⟨⟨_,_,_,x.has,x.sel,f,e⟩,rfl,rfl⟩

variable {n} (proper : H.Proper n)
include proper

lemma mark {j t} (ht : N.Level j t) (hx : x.Sees t) : x.Marked j :=
  (p.wire.cut proper x.residue x.sel ht.num).mpr fun i hi =>
    F.residue_eq_zero.mpr ((hx i).trans_lt
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (ht.pos hi))))

lemma next {i : Fin d} (m : x.Marked i) :
    x.Marked (i.val+1) ↔ x.sight i < 1 :=
  (p.wire.vanish proper x.residue m).trans F.residue_eq_zero

end Rider

namespace Workshop

variable (k : Workshop W ct P Z B N ℓ m u)
include k

lemma mount (g : Glimpse B ct W ℓ) (l : u g.site < m) :
    ∃ p ∈ B, ∃ x : Rider W ct ℓ p, x.site = g.site ∧ x.sight = g.read := by
  obtain ⟨p,hp,f,e,r⟩ := g.see
  exact ⟨p,hp,⟨_,_,_,g.has,k.root (k.loc.located g.has l) (ct.red ..),f,e⟩,rfl,r⟩


lemma rider_low {t} {p : Face H} {x : Rider W ct ℓ p}
    (hp : p ∈ B) (hx : x.Sees t) : profile B ct W ℓ u m t ≤ u x.site :=
  (glass ..).F_le k.bounded (x := x.glimpse hp) m hx

lemma twins {p q : Face H} {x : Rider W ct ℓ p} {y : Rider W ct ℓ q}
    (hp : p ∈ B) (hq : q ∈ B) (hx : u x.site < m) (eq : y.site = x.site) :
    p.Twin q N x.lift y.lift F.lustre.shade :=
  k.twin_orig x.has (by rw [←eq]; exact y.has) hx hp hq x.eq y.eq

lemma rider {t c} (lt : profile B ct W ℓ u m t < c) (le : c ≤ m) :
    ∃ p ∈ B, ∃ x : Rider W ct ℓ p, x.Sees t ∧ u x.site < c := by
  obtain ⟨g,hg,l,h⟩ := Meter.find lt (lt.trans_le le)
  obtain ⟨p,hp,x,e,r⟩ := k.mount g l
  exact ⟨p,hp,x,fun i => r ▸ hg i,by rwa [e]⟩


lemma rider_axis {n} (proper : H.Proper n) (axles : Axled B)
    {j t} (ht : N.Level j t) {c} (lt : profile B ct W ℓ u m t < c) (le : c ≤ m) :
    ∃ a : Axis H ht.num, a.toFace ∈ B ∧
      ∃ x : Rider W ct ℓ a.toFace, x.Sees t ∧ u x.site < c := by
  obtain ⟨p,hp,x,h,l⟩ := k.rider lt le
  obtain ⟨a,ha,g⟩ := axles j ht.num _ (x.mark proper ht h)
  obtain ⟨y,e,_⟩ := x.toFace a.toFace g
  exact ⟨a,ha,y,(k.twins hp ha (l.trans_le le) e).pass ht h,by rwa [e]⟩

end Workshop
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
