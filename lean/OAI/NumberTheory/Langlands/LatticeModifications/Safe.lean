module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorVault
import OAI.NumberTheory.Langlands.LatticeModifications.ChartAgreement
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

/-!
# Keeping global coordinates on enlargement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust PIT

theorem Housed.word_iff {α : Type} [DecidableEq α] {B D : Finset α} {g : α → ℤ}
    (h : Housed B g) (s : B ⊆ D) :
    IsDeg B g ↔ IsDeg D g := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A,a,rfl⟩; exact ⟨A, a.trans s, rfl⟩
  · rintro ⟨A,_,rfl⟩
    refine ⟨A, fun t ht => ?_, rfl⟩
    by_contra r
    simpa [_root_.OAI.NumberTheory.Langlands.LatticeModifications.deg,ht] using h t r

namespace Supply.Tray

theorem voucher_sub (T : Tray) (g : Grade) : T.voucher g ⊆ T.kit.tokens := by
  unfold voucher
  split
  next h => exact h.choose_spec.1
  exact Finset.empty_subset _

theorem voucher_agrees {T T' : Tray} {g : Grade} (s : T ⊆ T') (h : Housed T.kit.tokens g) :
    T.voucher g = T'.voucher g := by
  by_cases r : IsDeg T.kit.tokens g
  · obtain ⟨A,a,rfl⟩ := r
    rw [voucher_eq a, voucher_eq (a.trans (tokens_mono s))]
  · rw [voucher,dite_eq_right r, voucher,dite_eq_right ((h.word_iff (tokens_mono s)).not.mp r)]

end Supply.Tray

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}

theorem Costumer.collect_eq {T T' : Tray} {g : Grade}
    (s : T ⊆ T') (n : T'.Names) (e : Mill.Agrees T.badges (E.mill T) (E.mill T'))
    (h : Housed T.kit.tokens g) : E.collect T g = E.collect T' g := by
  unfold collect
  rw [← Tray.voucher_agrees s h, ← Tray.cell_eq n s (T.voucher_sub g), Mill.safeCol, Mill.safeCol,
    e.cell ((n.mono s).fits (T.voucher_sub g))]

namespace Costume

variable {S : Script} {x : Costume E S} {a a' : S.Record} {A : Tokens} {g : Grade}

structure Safe (x : Costume E S) (a : S.Record) : Prop where
  names : a.tray.Names
  valid : (x.chart a).Valid a.tray.badges

theorem Ready.safe (h : x.Ready) (sa : a.Sound) : x.Safe a :=
  ⟨sa.names, h.valid a sa⟩

namespace Safe

variable [ChartKit] (s : x.Safe a)

include s

theorem book : (x.book a).Valid a.tray.kit.tokens :=
  ChartKit.weaveBook s.names s.valid.signed

theorem focused : (x.gear a).Focused a.tray.kit.tokens :=
  Book.grade_focused s.book

theorem agrees : Book.Agrees a.tray.kit.tokens (x.gear a).book (x.book a) :=
  (Book.grade_spec s.book).2

theorem ok (h : A ⊆ a.tray.kit.tokens) : x.DepositOK a a.tray (deg A) := by
  refine ⟨rfl, ⟨A,h,rfl⟩, ?_⟩
  rw [Tray.voucher_eq h]
  exact (s.agrees.obj h).symm

theorem deposit (h : A ⊆ a.tray.kit.tokens) :
    ArrowEq (x.deposit a a.tray (deg A)) ((x.chart a).stow (a.tray.cell A)) := by
  unfold Costume.deposit
  simp only [dite_eq_left (s.ok h)]
  refine (castArrow_arrowEq ..).trans ?_
  rw [Tray.voucher_eq h]
  exact .rfl

theorem withdraw (h : A ⊆ a.tray.kit.tokens) :
    ArrowEq (x.withdraw a a.tray (deg A)) ((x.chart a).draw (a.tray.cell A)) := by
  unfold Costume.withdraw
  simp only [dite_eq_left (s.ok h)]
  refine (castArrow_arrowEq ..).trans ?_
  rw [Tray.voucher_eq h]
  exact .rfl

theorem split (g) :
    x.deposit a a.tray g ≫ₐ x.withdraw a a.tray g = aid _ := by
  by_cases hg : IsDeg a.tray.kit.tokens g
  · obtain ⟨A,h,rfl⟩ := hg
    refine (((s.deposit h).seq (s.withdraw h)).trans ?_).eq
    have hc := s.names.fits h
    erw [Chart.stow, Chart.draw, Mor.seq_assoc, ← Mor.seq_assoc _ _ ((x.weave a).retract _),
      s.valid.quotient.col hc.sub, Mor.aid_seq, s.valid.signed.split hc]
    exact ArrowEq.aid (s.agrees.obj h).symm
  · have z : IsZeroA ((x.gear a).v g) := by rw [s.focused g hg]; exact .zero _
    exact (z.eq_to _).trans (z.eq_to _).symm

end Safe

structure ExtendsSafe (x : Costume E S) (a a' : S.Record) : Prop where
  sub : a.tray ⊆ a'.tray
  left : x.Safe a
  right : x.Safe a'
  charts : Chart.Agrees a.tray.badges (x.chart a) (x.chart a')

theorem Ready.extendsSafe (h : x.Ready) (s : a.Sound) (s' : a'.Sound)
    (e : a'.Enlarges a) : x.ExtendsSafe a a' :=
  ⟨e.sub, h.safe s, h.safe s', h.agrees s s' e⟩

namespace ExtendsSafe
variable (h : x.ExtendsSafe a a')

include h

theorem collect (t : Housed a.tray.kit.tokens g) : E.collect a.tray g = E.collect a'.tray g :=
  Costumer.collect_eq h.sub h.right.names h.charts.ambient t

variable [ChartKit]

theorem both (t : Housed a.tray.kit.tokens g) :
    ArrowEq (x.deposit a a.tray g) (x.deposit a' a'.tray g) ∧
    ArrowEq (x.withdraw a a.tray g) (x.withdraw a' a'.tray g) := by
  have ts := Tray.tokens_mono h.sub
  by_cases r : IsDeg a.tray.kit.tokens g
  · obtain ⟨A,s,rfl⟩ := r
    have s' := s.trans ts
    have f := h.left.names.fits s
    refine ⟨(h.left.deposit s).trans (ArrowEq.trans ?_ (h.right.deposit s').symm),
      (h.left.withdraw s).trans (ArrowEq.trans ?_ (h.right.withdraw s').symm)⟩ <;>
      rw [← Tray.cell_eq h.right.names h.sub s]
    · exact (h.charts.weave.inc f).seq (h.charts.col f).up
    · exact (h.charts.col f).down.seq (h.charts.weave.retract f)
  · have r' := (t.word_iff ts).not.mp r
    have o : ¬ x.DepositOK a a.tray g := fun u => r u.2.1
    have o' : ¬ x.DepositOK a' a'.tray g := fun u => r' u.2.1
    simp only [deposit, withdraw, dite_eq_right o, dite_eq_right o']
    rw [h.left.focused g r, h.right.focused g r', h.collect t]
    exact ⟨.rfl, .rfl⟩

theorem lift {c d : Atom K Grade} {f : x.entry a c d} {f' : x.entry a' c d}
    (z : ArrowEq f.arr f'.arr) (t : Housed a.tray.kit.tokens (d.g - c.g)) :
    ArrowEq (x.lift a a.tray c d f) (x.lift a' a'.tray c d f') := by
  refine z.seq ((((h.both t).1.wl rfl).seq ?_).map x.B.F)
  rw [h.collect t]
  exact .rfl

end ExtendsSafe
end Costume
end OAI.NumberTheory.Langlands.LatticeModifications
