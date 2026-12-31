module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff.TariffSum
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff.LeakAmp

/-!
# Paying an invoice
Measuring the patterned claim of a wage with leakage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology
open scoped Ac

variable {I D : Type} {M : Machine I} {s : Station I}

namespace Tariff
variable {p : Lamps M} {A : I → Tokens} {x : Qty} {m : I → Marker}
    {q : Sheet M.N D} {P Q S : Plate p}
    (h : Bill s x q P Q S) (a : Site s x A m)
    (f : Fits s A m q.box.use)

abbrev Prefix (M : Machine I) (A : I → Tokens) (b : Batch M.N) :=
  (Batch.text M A).mul b

abbrev Crumb (M : Machine I) (A : I → Tokens) :=
  Prefix M A (.unit _)

abbrev page (M : Machine I) (A : I → Tokens) (e : ∀ i, Slip M i) :
    Receipts M (Crumb M A) := fun i _ => e i

theorem crumb_word (M : Machine I) (A) (i) (j) :
    word ((Crumb M A i).term j) = A i :=
  (doughDial M i (A i)).wd ()

theorem page_ok {e : ∀ i, Slip M i} (v : Auth s A e) :
    Receipts.Valid s.U (page M A e) := by
  filter_upwards [v] with i d j
  rw [crumb_word]; exact d

include h a in
theorem page_turn {r : Receipts M (Crumb M A)}
    (vr : Receipts.Valid s.U r) {e : ∀ i, Slip M i} (v : Auth s A e) :
    Ble s p m (P.claim r) (P.claim (page M A e)) := by
  have u : Auth s A (fun i => r i ((),())) := by
    filter_upwards [vr] with i d
    specialize d ((),())
    rw [crumb_word] at d; exact d
  exact Ble.tiny_of (quote_switch a h.start h.full u v) (.of_forall fun i =>
    div_le_div_of_nonneg_right (dough_price (h.full i) P _ _ _) (s.unit_pos m i).le)

variable {r : Receipts M q.box} (ur : Receipts.Valid s.U r)
    {z : Receipts M (Prefix M A q.box)} (uz : Receipts.Valid s.U z)

abbrev Weld (q : Sheet M.N D) := Tape M (.unit _) q.box

variable {t : Scalars p} (c : Compat s t) (g : Weld q)
    (b : ∀ᶠ i in s.U.f, (g.map p i).range ≤ Q.claim r i ⊔ ((t i).app _).range)

include h a f c ur b uz

theorem gather :
    ∃ l : Weld q, ∃ e : ∀ i, Slip M i,
      Auth s A e ∧ Ble s p m
        (fun i => (copper p (A i) (t i) (g.val i) (l.val i)).push
          (P.claim (page M A e) i)) (S.claim z) := by
  have aux : ∀ᶠ i in s.U.f,
      ∃ l : ShotHere (q.box i), ∃ e : Slip M i, e.Valid (A i) ∧
      ((p i).Free (P.cut i e.root) →
        (p i).gap
          ((copper p (A i) (t i) (g.val i) l).push
            (P.packet i (dough (A i)) (fun _ => e))) (S.claim z i) ≤
        ∑ j, cellDebt P Q S (A i) (L (q.box i) j) e (r i j) (z i ((),j)) *
          (M.bench i).rank (W (q.box i) j)) := by
    filter_upwards [a.nonneg,clean h f,c,b,ur] with i n ⟨d,u⟩ ct rg v
    obtain ⟨l,k⟩ := drains (h.full i) Q _ _ d (g.val i) rg
    exact ⟨l,jar u ct (h.full i) k v h.wealth n P S (z i)⟩
  let (i : I) : Nonempty (ShotHere (q.box i)) := ⟨g.val i⟩
  let (i : I) : Nonempty (Slip M i) := ⟨⟨∅,∅,0⟩⟩
  obtain ⟨l,w⟩ := s.U.eventually_exists.mp aux
  obtain ⟨e,w⟩ := s.U.eventually_exists.mp w
  have u : Auth s A e := w.mono fun _ k => k.1
  refine ⟨l,e,u,Ble.tiny_of (debtSum h a f u ur uz) ?_⟩
  filter_upwards [w,h.free _ _ (a.ord h.toAdjusted u)] with i k v
  exact div_le_div_of_nonneg_right (k.2 v) (s.unit_pos m i).le

theorem draw (rc : Reckons s p) (w : Tight s x (x+q.tag.width) P P)
    (k : OrdLE s (x+q.tag.width) (P.push t) S)
    {y : Receipts M (Crumb M A)} (uy : Receipts.Valid s.U y) :
    Ble s p m (fun i => (silver p (A i) (g.val i)).push (P.claim y i)) (S.claim z) := by
  obtain ⟨l,e,u,d⟩ := gather h a f ur uz c g b
  refine ((page_turn h a uy u).along_push _).routed ?_
  have k := (Tendsto.add d (silvered c rc h.parcel h.full a.toMark a.use f h.white
    w k l (page_ok u) uz))
  rw [add_zero] at k
  apply Ble.tiny_of k
  refine .of_forall fun i => ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (silver_gap (g:=l.val i) (t:=t i) P S (z i) (e i)) (s.unit_pos m i).le

end Tariff

variable {ι : Type} [AddCommGroup D] {o : Office M D}
    {h : Heading D ι} {B : Kite.Provider M} {p : Sheet M.N D}
    {k : Bool} {Q : Plate o.lamp} {r : Receipts M p.box} {g : Shot M p.box}

theorem Ward.invoice_leak (w : Ward s o.duo h B) (rc : Reckons s o.lamp)
    (u : Invoice s o p k Q) (v : Receipts.Valid s.U r)
    {t} (l : Leak s o p k t)
    (b : ∀ᶠ i in s.U.f, (o.map g i).range ≤ Q.claim r i ⊔ ((t i).app _).range) :
    o.Pays s s.Open k p g where
  nonneg := u.nonneg
  raises := u.raises
  pay {x a} z A m hA op f c y z' uy uz := by
    have z₂ := u.raises x a z
    have white := w.rates.white z₂
    have n : Tariff.Bill s x p (o.duo.cut a c) Q (o.duo.cut (a+p.tag.yaw) (c||k)) :=
      ⟨w.toAdjusted,u.parcel,white,u.free z c,fun A B m j k n f => u.blend z A B m j k n f c,
        (w.protect z c).tight,(w.protect z₂ _).tight,w.toAnchor.wealth,w.full⟩
    exact Tariff.draw n ⟨hA,op⟩ f v uz l.compat (g.tape o.mask) b rc
      ((w.holds x a z _ white (le_add_of_nonneg_right u.nonneg)).2 c) (l.absorbs z c) uy

theorem leak_zero : Leak s o p k 0 where
  compat := .of_forall fun i X E => ((o.lamp i).eye.active.wr_zero X X E).symm
  absorbs {x a} _ c A m _ := by
    refine Ble.tiny_of tendsto_const_nhds (.of_forall fun i => ?_)
    change (o.lamp i).gap ((0 : Mor _ _).push _) _ / _ ≤ 0
    rw [Mor.zero_push,Lamp.gap_low _ bot_le,zero_div]

theorem Ward.invoice (w : Ward s o.duo h B) (rc : Reckons s o.lamp)
    (u : Invoice s o p k Q) (v : Receipts.Valid s.U r)
    (b : Through s.U o.toViewer Q g r) :
    o.Pays s s.Open k p g :=
  w.invoice_leak rc u v leak_zero (b.mono fun _ d => le_sup_of_le_left d)

omit [AddCommGroup D] in
/-- Root selectors carry a badge down to an ordinary mark. -/
theorem badge_root_ord {m} (d : s.Adjusted) (p : Sheet M.N D)
    (q : FreeParcel s p) (w : s.F.White p.tag.width) (b : Badge s p.box m)
    {Y} (r : RootOf s Y p.box) : OrdMark s p.tag.width Y m where
  white := w
  width := by
    apply (Near.from_approach q.approaches d.pad).congr_width
    filter_upwards [q.term,r] with i u ⟨j,v⟩
    exact (u j).2.symm.trans v.width.symm
  allowed := q.allowed.mono
    (r.mono fun _ ⟨_,v⟩ => v.subset.trans (p.box.subset_use ..))
  marked := by
    filter_upwards [r,b] with i ⟨j,v⟩ g
    exact ⟨principal_marked v (g.1 j),g.2.1.1⟩
  gate := b.mono fun _ u => u.2.2
  trim := d.trim _ (q.regular.mono
    (r.mono fun _ ⟨_,v⟩ => v.subset.trans (p.box.subset_use ..))).spare
  plain := r.mono fun _ ⟨_,v⟩ => v.plain

theorem voucher_invoice_week (d : s.Adjusted) (u : Voucher s o p k Q) :
    Invoice s o p k Q where
  parcel := u.parcel
  nonneg := u.white.nonneg
  raises := u.pays.raises
  free := u.pays.free
  blend {x a} z A Y m h _ r f b := by
    obtain ⟨n,v⟩ := u.badge
    exact u.pays.blend z b A Y m n h (badge_root_ord d p u.parcel u.white v r) f

theorem Ward.invoice_basis (w : Ward s o.duo h B) (rc : Reckons s o.lamp)
    (sales : o.duo.Sales s h)
    (u : Stuck s h o k p g) :
    o.Pays s s.Open k p g := by
  obtain ⟨a,r,v,b⟩ := u
  exact w.invoice rc (voucher_invoice_week w.toAdjusted
    ⟨a.toParcel,w.rates.white (w.rates.zone a.live),a.marked,sales _ _ a.live k⟩) v b

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
