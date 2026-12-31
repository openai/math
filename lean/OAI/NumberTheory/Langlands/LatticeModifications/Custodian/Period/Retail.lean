module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.TillLink
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.TillProof
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Endorse
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Display

/-!
# Transfer of annual funds and plates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
open Filter PIT Supply Teller Pillar Bakery Wall
open scoped Ac

variable {I : Type} {M : Machine I}

section
variable {p : Lamps M} {h : Holders p} {σ ρ : Type} {O : Orchard σ} {O' : Orchard ρ}
  {s t : Station I} {R : M.Revision}

private lemma spigot_sync {N : Ac.{0}} [Tensor N] {Y Y' : N} {w : Spigot Y} {w' : Spigot Y'}
    (e : Y = Y') (val : ArrowEq w.val w'.val) : Sync Spigot w w' := by
  cases e
  cases w; cases w'
  cases val.src
  exact Sync.of_eq (congrArg _ val.eq)

variable {q : Period s h O} {q' : Period (M := M.revise R) t h O'} {x : Qty}

section reel

variable {D D' : Type} [AddCommGroup D] [Module ℚ D] [AddCommGroup D'] [Module ℚ D']
  {c : D} {d : D'} {fee : D →+ O.Fee} {fee' : D' →+ O'.Fee}
  {v : Reel (M.revise R) D'}

private lemma retail_endorse (g : q.Good) (rev : Revisit s t R) (w : s.F.White x)
    (ref : (q.reel fee).Reflects (R := R) v s x c d)
    {r : ℚ} (pos : 0 < r) :
    Endorsed (M := M.revise R) (h := h) t (q.marking (fee (r • c))) (r • x)
      (tickets v (r • x) (r • d)) := by
  unfold Endorsed
  rw [rev.season]
  filter_upwards [rev.agrees, g.mark_step (a := fee (r • c)) (white_scale w pos)] with i eq paint
  intro n pn A z pass width
  have step := pass.1
  have pv : v.pass ((n : ℚ)⁻¹ • (r • x)) ((n : ℚ)⁻¹ • (r • d)) i A z := pass.2.2
  rw [smul_smul, smul_smul] at pv
  obtain ⟨sub, z', buy, val⟩ := (ref _ (by positivity) _ _ _).mp pv
  unfold reel at buy
  change q.buy (fee _) i A z' at buy
  rw [← smul_smul, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast] at buy
  exact sync_buy (g := h.gears i) _
    (spigot_sync (eq A sub).symm val) ⟨_, paint n pn A sub step width, buy⟩

lemma Good.retail (g : q.Good) (g' : q'.Good) (rev : Revisit s t R) (w : s.F.White x)
    (ref : (q.reel fee).Reflects (R := R) v s x c d)
    (live : O'.Live (q'.annual.ink x) (fee' d))
    {r : ℚ} (pos : 0 < r)
    (fol : q'.Follows (q.marking (fee (r • c))) (fee' (r • d))) :
    q'.Finances fee' v (r • x) (r • d) :=
  g'.endorse (live_scale g'.sound live pos) fol (retail_endorse g rev w ref pos)

end reel

section plate
variable {m : I → Marker} {A : I → Tokens}

private lemma tiny {f g : I → ℝ}
    (rev : Revisit s t R) (mark : OrdMark s x A m)
    (light : (h.cash t m).pays g 0)
    (eq : ∀ᶠ i in s.U.f, 0 ≤ f i ∧ f i = g i) :
    (h.cash s m).pays f 0 := by
  obtain ⟨_, C, bound⟩ := rev.marks _ _ _ mark
  unfold Cash.pays at *
  have paid := light.const_mul C
  rw [mul_zero] at paid
  rw [show t.U.f = s.U.f by rw [rev.season]] at paid
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds paid ?_ ?_
  · filter_upwards [eq, (h.cash s m).pos] with i hi pos
    exact div_nonneg hi.1 pos.le
  · filter_upwards [eq, bound] with i hi le
    rw [← hi.2, ← mul_div_assoc]
    simp only [Holders.cash_unit]
    have pos (u : Station I) : 0 < (h i).width * u.unit m i := mul_pos (h i).pos (Scale.unit_pos ..)
    rw [div_le_div_iff₀ (pos s) (pos t)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le (h i).pos.le) hi.1).trans_eq
      (by ring)

set_option backward.isDefEq.respectTransparency.types false in
private lemma smudge {A : I → Tokens} {E L : Piece h A} {E' L' : Piece (M := M.revise R) h A}
    (rev : Revisit s t R) (mark : OrdMark s x A m)
    (light : (h.cash t m).Light E' L')
    (left : ∀ᶠ i in s.U.f, Sync (h i).c.Cut (E i) (E' i))
    (right : ∀ᶠ i in s.U.f, Sync (h i).c.Cut (L i) (L' i)) :
    (h.cash s m).Light E L := by
  apply tiny rev mark light
  filter_upwards [left, right] with i l r
  exact ⟨gap_nonneg .., syncGap (g := h.gears i) l r⟩

private lemma shows_reseat {b : Bench} {p : Lamp b} {h : Holder p}
    {Y Y' : b.N} (eq : Y' = Y) {e : h.c.Cut Y'} {z : p.Cut Y'}
    (showz : h.Valid ∧ h.sal e ∧ h.showCut e = z) :
    let f := reseat (g := h.gear) Y e
    h.Valid ∧ h.sal f ∧ h.showCut f = (eq ▸ z) := by
  cases eq
  simpa [reseat] using showz

private lemma frames (g : q.Good) (a) :
    h.Frames s.U (q.panel a) (q.annual.plate 0 a) :=
  Holders.frames (g.sleeve.mono (fun _ z => z.valid)) (q.booklet.pin_sal ..)

private lemma paint_both [PrintingKit]
    (g : q.Good) (g' : q'.Good) (rev : Revisit s t R) {a : O.Fee} {b : O'.Fee}
    (live : O'.Live (q'.annual.ink x) b) (fol : q'.Follows (q.marking a) b)
    (mark : OrdMark s x A m) :
    let l := fun i => (q.annual.plate 0 a).cut i (A i)
    let r := fun i => ((q'.annual.plate 0 b).retake (M := M) (R := R)).cut i (A i)
    Ble s p m l r ∧ Ble s p m r l := by
  intro l r
  have mark' := (rev.marks _ _ _ mark).1
  let E : Piece h A := (q.panel a).on A
  let L' : Piece (M := M.revise R) h A := (q'.panel b).on A
  let E' : Piece (M := M.revise R) h A := fun i => reseat (g := h.gears i) _ (E i)
  let L : Piece h A := fun i => reseat (g := h.gears i) _ (L' i)
  have old : ∀ᶠ i in s.U.f, (M.revise R).V i (A i) = M.V i (A i) := by
    filter_upwards [rev.agrees, mark.allowed.valid] with i agr sub
    exact agr _ sub

  have left : ∀ᶠ i in s.U.f, Sync (h i).c.Cut (E i) (E' i) :=
    old.mono fun i eq => (reseat_sync (g := h.gears i) eq.symm _).symm
  have right : ∀ᶠ i in s.U.f, Sync (h i).c.Cut (L i) (L' i) :=
    old.mono fun i eq => reseat_sync (g := h.gears i) eq _
  have ink : q'.Inked b E' := by
    apply g'.inked_mark mark' live fol
    rw [rev.season]
    filter_upwards [left, g.mark_page (a := a) (PrintingKit.ord mark)] with i li hi
    exact ⟨hi.1, li.symm.trans hi.2⟩
  have ink' : q'.Inked b L' := g'.inked mark' live.valid
  have left_show : h.Shows s.U E l := frames g a A
  have right_show : h.Shows s.U L r := by
    have played := frames g' b A
    unfold Holders.Shows at played
    rw [rev.season] at played
    filter_upwards [old, played] with i eq play
    simp only [r, Plate.retake, Plate.cut]
    rw [dite_eq_left eq]
    exact shows_reseat eq play
  exact ⟨left_show.ble right_show
    (smudge rev mark (g'.compare mark' live.valid ink ink') left right),
    right_show.ble left_show
    (smudge rev mark (g'.compare mark' live.valid ink' ink) right left)⟩

theorem Good.alike [PrintingKit] (g : q.Good) (g' : q'.Good) (rev : Revisit s t R)
    {a : O.Fee} {b : O'.Fee} (live : O'.Live (q'.annual.ink x) b)
    (fol : q'.Follows (q.marking a) b) :
    (q.annual.plate 0 a).Alike (R := R) (q'.annual.plate 0 b) s x :=
  ⟨(fun _ _ h => (paint_both g g' rev live fol h).1),
    fun _ _ h => (paint_both g g' rev live fol h).2⟩

end plate
end

namespace Till

variable {s t : Station I} {R : M.Revision} {v : Viewer M} {h : Holders v.lamp}
  {X Y : Roster} {S : Wall.Shape X} {T : Wall.Shape Y}
  {P : Counter S s.F} {Q : Counter T t.F}

variable [PeriodKit] [WageKit] [PrintingKit] [EpisodeKit] [RaiseKit]

theorem sync {a : Till s v h P} {b : Till t (v.revise R) h Q} {x c d}
    (l : a.Opened) (r : b.Opened) (rev : Revisit s t R)
    (can : a.Retails (R := R) b x c d) :
    a.deposit.Sync (R := R) b.deposit x c d := by
  have g := l.bank.toGood
  have g' := r.bank.toGood
  have live := r.live can.right
  constructor
  · rintro (_|_)
    · have fol := can.high 1 one_pos
      rw [one_smul, one_smul] at fol
      exact g.alike g' rev live fol
    · exact g.alike g' rev (live.shift g'.sound r.ready.window.le) can.low
  · have w := l.white can.left
    have ne : x ≠ 0 := by
      rintro rfl
      obtain ⟨i, h⟩ := l.bank.slots
      obtain ⟨k, hk⟩ := w.positive i h
      exact lt_irrefl _ hk
    obtain ⟨v', ref⟩ := Reel.Reflects.transfer a.reel s R ne c d
    obtain ⟨rel, knit⟩ := l.active.reel _ _ can.left
    exact ⟨_, v', ref, rel, r.active.reserve.reliable (r.white can.right) live
      (fun t p => g.retail g' rev w ref live p (can.high t p)), knit⟩

theorem linkKit : LinkKit where
  toTillKit := kit
  sync := sync

end Till
end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
