module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Option
public import OAI.NumberTheory.Langlands.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Bank

/-! # Basic policy of bare coupons -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
open AG Space

variable {R : Roster} {S : Shape R} {c : S.Center} {A : Ordnance S} {n : ℕ+}
  {L : c.Latch A.T n}
  (b : A.Body)

include b in
lemma Stocked.issue (s : L.Stocked A) (u : L.M.Loose A.N)
    {U} (hU : A.D.Coin U) :
    ∃ (X : A.Rig) (e : _), L.Priced U X e := by
  obtain ⟨X,h,v,t⟩ := s U hU
  obtain ⟨Y,⟨q⟩⟩ := Ordnance.Cell.exists_over b X.cell.holds h L.pol u
  obtain ⟨f⟩ := L.cloak.handle_exists q b t.clopen t.stable
  exact ⟨Y.rig X.r,f.fee,hU,q,v,f,t,rfl⟩

section
variable (L) {O : Layer S}
  {X : A.Cell O} (q : X.Over L.M)

set_option backward.isDefEq.respectTransparency.types false in
lemma pull_thread (w) :
    EPicR.pull q.toBase.gdMap (L.thread w) = X.farm.hrz w := by
  have t : L.thread w = L.M.special.hrz w := by
    rw [L.M.special.hrz_eq L.high, Special.pull_low]
    rfl
  rw [t]; exact q.toBase.pull_hrz L.high w

lemma pull_tip :
    EPicR.pull q.toBase.gdMap L.tip = - X.farm.cl (L.cloak.face q) := by
  rw [tip,EPicR.pull_cls,Drape.face,Farm.cl_imprint,neg_neg,L.cloak.total_sp]
  rfl

end

namespace Priced
open VDivR
variable {U V : Set A.D.Stone} {X : A.Rig} {e f : VDivR X.farm.param}

lemma coin (p : L.Priced U X e) : A.D.Coin U := p.1

lemma eff (p : L.Priced U X e) : Eff e := by
  obtain ⟨-,_,_,g,-,rfl⟩ := p
  exact g.eff

include b

lemma fund (p : L.Priced U X e) {κ} (u : L.Bank κ) (h : 0 < κ) :
    X.farm.hrz S.principal - κ • X.farm.cl e ∈ X.farm.special.gd.weak := by
  obtain ⟨-,q,_,g,-,rfl⟩ := p
  apply (b.day X.cell).refund (g.portion b) (b.width _ S.valid_principal) h.le
  rw [← L.pull_thread q,sub_eq_add_neg,← smul_neg,← L.pull_tip,← map_smul,
    ← map_add]
  exact GD.weak_pull _ u.2

lemma below (p : L.Priced U X e) : Eff ((n:ℕ) • scalar _ - e) := by
  obtain ⟨-,_,_,g,-,rfl⟩ := p
  exact L.cloak.below b g

lemma atOver (p : L.Priced U X e) (q : X.cell.Over L.M) :
    ∃ (v : _) (g : L.cloak.Handle q v), L.Selects X.r q.le U v ∧ g.fee = e := by
  obtain ⟨-,k,r⟩ := p
  rw [Ordnance.Cell.Over.unique b L.pol q k]; exact r

variable (a : Charted X.O.sp)
include a

lemma empty (p : L.Priced ∅ X e) : e = 0 := by
  obtain ⟨-,_,_,g,t,rfl⟩ := p
  exact g.empty_fee b (t.unique a (.empty ..))

lemma unique (p : L.Priced U X e) (r : L.Priced U X f) : e = f := by
  obtain ⟨-,q,_,g,t,rfl⟩ := p
  obtain ⟨_,k,j,rfl⟩ := r.atOver b q
  exact g.fee_eq_of_eq b k (t.unique a j)

lemma mono (p : L.Priced U X e) (r : L.Priced V X f) (h : U ⊆ V) :
    X.farm.Portion f e := by
  obtain ⟨-,q,_,g,t,rfl⟩ := p
  obtain ⟨_,k,j,rfl⟩ := r.atOver b q
  exact g.incl_portion b k (t.mono a j h)

lemma apart (p : L.Priced U X e) (r : L.Priced V X f) (h : Disjoint U V) :
    Disjoint (X.farm.supp e) (X.farm.supp f) := by
  obtain ⟨-,q,_,g,t,rfl⟩ := p
  obtain ⟨_,k,j,rfl⟩ := r.atOver b q
  exact g.apart b k (t.disjoint a j h)

lemma union (p : L.Priced U X e) (r : L.Priced V X f) (h : Disjoint U V) :
    L.Priced (U ∪ V) X (e + f) := by
  constructor
  · exact ⟨p.coin.clopen.union r.coin.clopen,
      fun j hj => by rw [Set.preimage_union,p.coin.fixed j hj,r.coin.fixed j hj]⟩
  obtain ⟨-,q,_,g,t,rfl⟩ := p
  obtain ⟨_,k,j,rfl⟩ := r.atOver b q
  exact ⟨q,_,g.union b k (t.disjoint a j h),t.union j,g.union_fee b k _⟩

end Priced
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
