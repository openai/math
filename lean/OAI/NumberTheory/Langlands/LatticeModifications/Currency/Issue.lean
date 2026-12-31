module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.FullAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Full.Eligibility
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Passivity
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Drop

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

/-!
# Augmenting canonical gauges

We keep a venue's entire index list at its original wires, and add finitely
many new slots, each using an active gauge change on any venue index.
Every booth from the original hall can still be used.
-/

namespace Full

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {x y u : Venue.{1} d r} {M : Type}
  {s : Pocketlet T r}

structure Pile (x : Venue.{1} d r) where
  ι : Type
  extra : ι → Slot (.id S) x

namespace Pile

def empty (x : Venue.{1} d r) : Pile x :=
  ⟨Empty,Empty.elim⟩

variable {I : Type}
def requested (p : I → Pose (.id S) x) : Pile x :=
  ⟨Σ i, (p i).shape.Label, fun ij => (p ij.1).slot ij.2⟩

lemma finite_requested [Finite I] {p : I → Pose (.id S) x} (h : ∀ i, (p i).Good) :
    Finite (requested p).ι := by
  have (i : I) : Finite (p i).shape.Label := (h i).projects.ok.finite
  change Finite (Σ i, _)
  infer_instance

def slot (p : Pile x) : x.ix ⊕ p.ι → Slot (.id S) x :=
  Sum.elim (standard x) p.extra

def Fits (p : Pile x) (s : Pocketlet T r) : Prop :=
  ∀ i, d.Supports s.zoneᶜ (p.extra i).twist.hom

lemma empty_fits (x : Venue.{1} d r) (s : Pocketlet T r) :
    (empty x).Fits s := fun i => Empty.elim i

abbrev mint (p : Pile x) (h : p.Fits s) : Mint (.id S) (s.shrink x) where
  ix := _
  idx i := (p.slot i).idx
  wire i := (p.slot i).wire
  twist i := (p.slot i).twist
  support i := by
    cases i with
    | inl i => change d.Supports _ (aid _); exact d.supports_aid _ _
    | inr j => exact h j

lemma implanted (p : I → Pose (.id S) x) (h : (requested p).Fits s) (i) :
    (p i).Implanted ((requested p).mint h) :=
  fun j => ⟨.inr ⟨i,j⟩,rfl⟩

variable (p : Pile x) (h : p.Fits s)

lemma hasStandard : (p.mint h).HasStandard :=
  fun _ => ⟨.inl _,rfl⟩

abbrev booth (b : Booth x.hall) : Booth (p.mint h).lodge.down where
  shape := b.shape
  idx j := .inl (b.idx j)
  price := b.price
  edge := b.edge
  move := b.move

set_option backward.isDefEq.respectTransparency.types false in
lemma booth_good [TensorMeasured S] (hx : x.hall.Good) {b : Booth x.hall}
    (hb : b.Good) : (p.booth h b).Good := by
  have g := (p.mint h).up_good (s.hall_good hx)
  apply Lodge.goodBooth _ g
  refine Booth.good _ g hb.projects (fun a t k => ?_)
  change
    (A.wr (aid _) a ≫ₐ ((x.hall.atom _).run _).hom) ≫ₐ (b.move t k).app _ =
    F.map (b.edge _ _ ▷ₐ a) ≫ₐ A.wr (aid _) a ≫ₐ ((x.hall.atom _).run _).hom
  simp only [Active.wr_aid,Mor.aid_seq]
  exact hb.edge a t k

set_option backward.isDefEq.respectTransparency.types false in
lemma covers [TensorMeasured S] (hx : x.hall.Good) (hc : x.hall.Covers) :
    (p.mint h).lodge.down.Covers := by
  classical
  intro t
  obtain ⟨P,v⟩ := hc (t.image (p.mint h).idx)
  refine ⟨P,fun i hi => ?_⟩
  obtain ⟨w⟩ := v _ (Finset.mem_image_of_mem _ hi)
  exact ⟨{
    J := w.J
    booth j := p.booth h (w.booth j)
    label := w.label
    good j := p.booth_good h hx (w.good j)
    cost := w.cost
    proj := w.proj
    incl := w.incl
    total := w.total }⟩

private lemma small (hf : Finite p.ι) :
    ∃ z, T.Tiny z ∧ ∀ i, d.Supports z (p.extra i).twist.hom := by
  classical
  suffices ∀ t : Finset p.ι, ∃ z, T.Tiny z ∧ ∀ i ∈ t, d.Supports z (p.extra i).twist.hom by
    let inst := Fintype.ofFinite p.ι
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨⊥,T.tiny_bot,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨z,hz,h⟩ := ih
    obtain ⟨w,hw,k⟩ := d.exists_tiny (p.extra i).twist.hom
    refine ⟨_,hz.sup hw,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact k.mono le_sup_right
    · exact (h j hj).mono le_sup_left

lemma choose_fits (hr : T.Bank r)
    [Finite I] {a : I → Pose (.id S) x} {b : I → Pose (.id S) y}
    (ha : ∀ i, (a i).Good) (hb : ∀ i, (b i).Good) :
    ∃ s, (requested a).Fits s ∧ (requested b).Fits s := by
  obtain ⟨z,hz,f⟩ := (requested a).small (finite_requested ha)
  obtain ⟨w,hw,g⟩ := (requested b).small (finite_requested hb)
  let s : Pocketlet T r := ⟨r \ (z ⊔ w),sdiff_le,hr.sdiff (hz.sup hw)⟩
  have le : z ⊔ w ≤ s.zoneᶜ := le_compl_iff_disjoint_right.mpr disjoint_sdiff_self_right
  exact ⟨s, fun i => (f i).mono (le_sup_left.trans le), fun i => (g i).mono (le_sup_right.trans le)⟩

end Pile

/-!
# Mixing condition and credit

The remaining criterion for a full ledger: canonical kernels still lift
to passive kernels after gauge change at every selected pair of slots,
including mixed pairs (one slot standard). Bank credit itself needn't be
assumed on lifts: using an intermediate lift on a mixed pair, transport
credit along one gauge at a time.
-/

def Pool (D : Deal x.hall y.hall M) (p : Pile x) (q : Pile y) :=
  ∀ i j, Mix D (p.slot i) (q.slot j)

variable {Dx : Deal x.hall y.hall M} {Du : Deal y.hall u.hall M}
  {bank : Bank S} [GeneralizedBooleanAlgebra M]

lemma Pool.lifts {p : Pile x} {q : Pile y} (h : Pool Dx p q)
    (latch : Latch d) (duel : Duel bank A) (hd : Dx.Good bank) (hp : p.Fits s) (hq : q.Fits s) :
    ∃ c, (p.mint hp).Swivels (q.mint hq) c (s.deal Dx) ∧ ∀ i j ω, bank (c.ker i j ω) 0 := by
  choose K hK using fun i j ω => h i j ω
  refine ⟨⟨K,fun i j => Dx.mass (p.slot i).idx (q.slot j).idx⟩,
    ⟨fun i j ω => ?_, fun _ _ _ => rfl⟩,fun i j ω => ?_⟩
  · rw [Tax.id_liftCut]
    exact hK i j ω
  · exact (hK i j ω).symm.credit latch duel (hd.credit ..)

/-- Suffices to get compatible lifts on the extended lists. -/
lemma fromPools [TensorMeasured S] {ι : Type} [Finite ι]
    {p : ι → Pose (.id S) x} {q : ι → Pose (.id S) y}
    {P Q} (g : CanIssue x y u Dx Du bank P Q)
    (ha : ∀ i, (p i).Good) (hb : ∀ i, (q i).Good)
    (o : Pool Dx (.requested p) (.requested q))
    (v : Pool Du (.requested q) (.empty u)) :
    ∃ (s : Pocketlet T r) (l : Ledger.{1,1} (.id S) s x y u M),
      Eq (α := Bank S) l.bank bank ∧ l.Valid Dx Du ∧
      (∀ i, (p i).Implanted l.X) ∧ (∀ i, (q i).Implanted l.Y) ∧
      l.X.HasStandard ∧ l.Y.HasStandard ∧ l.U.HasStandard := by
  obtain ⟨s,ax,by'⟩ := Pile.choose_fits g.reserve ha hb
  have e := Pile.empty_fits u s
  obtain ⟨D,t,hD⟩ := o.lifts g.latch g.duel g.ordinary ax by'
  obtain ⟨D',t',hD'⟩ := v.lifts g.latch g.duel g.paid by' e
  let l : Ledger.{1,1} (.id S) s x y u M :=
    { X := Pile.mint _ ax, Y := Pile.mint _ by', U := Pile.mint _ e
      ordinary := D, paid := D', bank := bank }
  refine ⟨s,l,rfl,?_,Pile.implanted _ ax,Pile.implanted _ by',
    Pile.hasStandard _ ax,Pile.hasStandard _ by',Pile.hasStandard _ e⟩
  exact ⟨Pile.covers _ ax g.ordinary.left g.xcovers, Pile.covers _ by' g.ordinary.right g.ycovers,
    Pile.covers _ e g.paid.right g.ucovers, g.ordinary.closed,t,t',hD,hD'⟩

/-!
# Mixed pairs from either pose

Propagate passive lifts across *all* canonical slots by detection and
one-sided passivity (`rows`); this uses ordinary contact. For paid contact,
use the pullback condition on kernels.
-/

variable {p : Pose (.id S) x}

-- Auxiliary booth; passive edges irrelevant to detection.
private def aux (p : Pose (.id S) x) : Booth x.hall where
  shape := p.shape
  idx := p.idx
  price := p.price
  move := p.move
  edge _ _ := 0

variable [DetectAPI] [TensorMeasured S]

private lemma rows (latch : Latch d) (reserve : T.Bank r) (hd : Dx.Good bank)
    (hp : p.Good) (cost : Controlled x.hall p.price)
    {b : Slot (.id S) y} (h : ∀ i, Mix Dx (p.slot i) b)
    (i : x.ix) :
    Mix Dx (standard x i) b := by
  apply mix_all latch reserve hd cost _ i
  exact ⟨aux p,hp.projects,fun l => ⟨_,_,h l⟩⟩

end Full

open Full

public theorem FullAPI.of_detection [DetectAPI] : FullAPI := by
  constructor
  intro S E _ _ _ _ _ _ F A T d r x y u M _ Dx Du bank ι _ hi p q k h hp hq pair
  obtain ⟨n⟩ := hi
  have g := h n
  have e : F.Exact := g.ordinary.left.scale.exact
  have grid m i j : Mix Dx ((p m).slot i) ((q m).slot j) :=
    fun ω => ⟨_,(pair m).test i j ω⟩
  have row m j i :=
    rows g.latch g.reserve g.ordinary (hp m) (h m).xcost (fun i => grid m i j) i
  have col m i j : Mix Dx ((p m).slot i) (standard y j) := by
    have t := rows g.latch g.reserve g.ordinary.swap (hq m) (h m).ycost
      (fun j => (grid m i j).swap e) j
    have v := t.swap e
    rw [Deal.swap_swap] at v
    exact v
  refine fromPools g hp hq ?_ ?_
  · rintro (i|⟨l,i⟩) (j|⟨m,j⟩)
    · exact Mix.standard_pair Dx i j
    · exact row m j i
    · exact col l i j
    · exact Mix.both (col l i _) (row m j _) g.latch
  · rintro j (k|k)
    · rcases j with j|⟨m,j⟩
      · exact Mix.standard_pair Du j k
      · suffices Mix Du.swap (standard u k) ((q m).slot j) by
          have v := this.swap e
          rw [Deal.swap_swap] at v
          exact v
        obtain ⟨i,f,hf⟩ := g.slip k
        intro ω
        obtain ⟨_,t⟩ := row m j i ω
        have v := pull_swivel e t f
        change ∃ _, Swivel d _ _ _ (F.sub (Du.swap.ker k ((q m).slot j).idx ω))
        erw [← hf]
        exact ⟨_,v⟩
    · exact Empty.elim k

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
