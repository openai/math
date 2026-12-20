module
public import OAI.NumberTheory.RankCircuits.Carillon.Depot
public import OAI.NumberTheory.RankCircuits.Carillon.Unison
public import OAI.NumberTheory.RankCircuits.Carillon.Damage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

open Tally

variable [A.BoxCompact]
variable {D : Instrument E V} {p : Permit} {d : Tag} {S Y : V.Pt}

theorem Trail.through_bound (h : D.Trail p S Y)
    (f : V.Pt → topS.R) (l : Legal (fun Z : Subtype (D.Trail p S) => f Z.val))
    {e : topS.R} (ne : 0 ≤ e)
    (step : ∀ d w X Z, D.Charged p S d w X Z →
      (f Z).val ≤ₐ[gS.v] ((w.E fun i => f (X i)) + e).val) :
    (f Y).val ≤ₐ[gS.v] (f S + topS.res (Q 460) * e).val := by
  let C := topS.res (Q 460)
  change (f Y).val ≤ₐ[gS.v] (f S + C*e).val
  have cm : gS.Mod C.val := by unfold C; rtrop
  have cp : 0 < C := by unfold C; rtrop
  by_contra n
  let gap := f Y - (f S + C*e)
  have g : 0 < gap ∧ ¬gS.Tiny gap.val := by unfold gap; rtrop
  let k := gap / (2*C)
  have pk : 0 < k ∧ ¬gS.Tiny k.val := by unfold k; rtrop only [cp,cm,g]
  have b := h.bound (by trop) f l (add_nonneg ne pk.1.le)
    (fun d w X Z a => by rw [← add_assoc]; rtrop only [pk,step d w X Z a])
  change f Y ≤ f S + C*(e+k) at b
  rw [mul_add, ← add_assoc, show C * k = gap/2 by unfold k; field_simp] at b
  cash only [g.1,b,show gap = f Y - (f S + C*e) from rfl]

private theorem Charged.push {w X} (h : D.Charged p S d w X Y) (i : V.Aut) :
    Y.d (i Y)^2 ≤ w.E (fun k => (X k).d (i (X k))^2) +
      2 * ((D.cost d (i Y) - D.cost d Y) + (D.cost d (i⁻¹ Y) - D.cost d Y)) := by
  have f :
      fid w X (i Y) + fid w X (i⁻¹ Y) ≤
      2 * fid w X Y + (Y.d (i Y)^2 + w.E (fun k => (X k).d (i (X k))^2))/2 := by
    unfold fid; focus_sum; intro k
    have q := Y.d_quad (i Y) (X k) (i (X k))
    rw [i.embeds.d] at q
    rw [show (i⁻¹ Y).d (X k) = Y.d (i (X k)) by rw [← i.embeds.d,i.apply_inv_apply]]
    cash [sq_nonneg (Y.d (i Y) - (X k).d (i (X k)))]
  have g := h.gap (i⁻¹ Y)
  rw [show Y.d (i⁻¹ Y) = Y.d (i Y) by rw [← i.embeds.d,i.apply_inv_apply,Pt.d_comm]] at g
  cash [h.gap (i Y)]

private def Rattles (D : Instrument E V) (p : Permit) (S : V.Pt) (δ : ℝˢ) (i : V.Aut) : Prop :=
  ∀ ⦃d Z⦄, D.Fired p S d Z → Bump δ Z (i Z) (D.cost d)

private theorem propagate (h : D.Trail p S Y) (d : D.Depot S)
    {δ : ℝˢ} (hn : 0 ≤ δ) (hm : gS.Mod δ) (i : V.Aut)
    (a : Rattles D p S δ i) (b : Rattles D p S δ i⁻¹) :
    dsq Y (i Y) ≤ₐ[gS.v] dsq S (i S) + Q 461 * δ := by
  let e := Q 457 * δ
  have me : gS.Mod e := by unfold e; trop
  have ne : 0 ≤ topS.res e := by unfold e; rtrop
  have z := h.through_bound (fun X => X.d (i X)^2) (by legal) ne
    (fun g w X Z f => by
      have r := a f.fired
      have l := b f.fired
      unfold Bump at r l
      have m : 4 * (δ * (D.cost g Z).val) ≤ e := by
        unfold e; xtrop only [hn,d.cost f.fired]
      xrtrop only [me,r,l,m,f.push i])
  have m : Q 460 * e ≤ Q 461 * δ := by unfold e; xtrop
  unfold dsq len
  xrtrop only [z,m,me]

structure Carillon (D : Instrument E V) (S : V.Pt) (P : Sync.Play V) (f : Ramp.Profile) : Prop where
  tuned : D.Tuned P S
  shape : Profiled P S f
  depot : D.Depot S

namespace Carillon

variable {P : Sync.Play V} {f : Ramp.Profile}
variable (h : D.Carillon S P f)
include h

private theorem rattles_turn {s : Move} {u}
    (m : Realizes s (wide u)) (a : Turn u) (o : FixedOff (pool p.retire) u) :
    Rattles D p S 0 (P s) :=
  fun _ _ y => bump_cost y.allows le_rfl
    (fun _ _ r => (h.tuned y r).damage_turn m a o)

theorem steady (y : D.Trail p S Y) : Steady P p.retire Y where
  mod := by trop only [h.shape.mod,show len Y S ≤ Q 456 from h.depot.back y,len_tri Y S 0]
  turn {s u} m a o := by
    have n := m.inv
    rw [← wide_inv] at n
    have w := h.rattles_turn (p:=p) n a.inv o.inv
    rw [map_inv] at w
    have z := propagate y h.depot le_rfl (by trop) _ (h.rattles_turn m a o) w
    trop only [z,h.shape.turn _ _ m a]

theorem evenTone (ok : RetireOK p.retire) (y : D.Fired p S d Y)
    {r t} (paid : d.Has r t) :
    D.EvenTone P p.retire r t Y :=
  ⟨h.tuned y paid,ok,h.steady y.output⟩

private theorem rattles_dil (ok : RetireOK p.retire) {s : Move} {x}
    (m : Realizes s (wide (dil x))) (score : ScoreOK p.retire outer x) :
    Rattles D p S chimeToll (P s) :=
  fun _ _ y => bump_cost y.allows (by trop)
    (fun _ _ r => (h.evenTone ok y r).damage_dil m score)

theorem echo (ok : RetireOK p.retire) (y : D.Trail p S Y) :
    Echo P p.retire S Y where
  near := by trop only [show len Y S ≤ Q 456 from h.depot.back y]
  steady := h.steady y
  disp x score := by
    have m := strike_realizes score
    have n := m.inv
    rw [← wide_inv, ← dil_neg] at n
    have w := h.rattles_dil ok n score.neg
    rw [map_inv] at w
    have z := propagate y h.depot (by trop) (by trop) _ (h.rattles_dil ok m score) w
    unfold lap
    trop only [z]

theorem unison : D.Unison S P f :=
  unison_of_echo h.shape (fun _ ok _ y => h.echo ok y)

private theorem rattles_slide (ok : RetireOK p.retire) {s : Move} {i j a}
    (ms : Realizes s (slider (markCol i) j a))
    (hi : i ∈ pool p.retire) (ne : markCol i ≠ j) (small : |a| ≤ (hsqrt m)⁻¹) :
    Rattles D p S chimeToll (P s) :=
  fun _ _ y => bump_cost y.allows (by trop)
    (fun _ _ r => (h.evenTone ok y r).damage_slide ms hi ne small)

theorem slide (ok : RetireOK p.retire) (y : D.Trail p S Y)
    {i j} (hi : i ∈ pool p.retire) (ne : markCol i ≠ j) :
    ∃ s, Realizes s (slider (markCol i) j (hsqrt m)⁻¹) ∧
      dsq Y (P s Y) ≤ ((Q 500)^899)⁻¹ := by
  obtain ⟨s,r,c⟩ := h.shape.onset.slide i j ne
  have r' := r.inv
  rw [slider_inv ne] at r'
  have w := h.rattles_slide ok r' hi ne (by rtrop)
  rw [map_inv] at w
  have z := propagate y h.depot (by trop) (by trop) _
    (h.rattles_slide ok r hi ne (by rtrop)) w
  exact ⟨s,r,by trop only [z,c]⟩

end Carillon
end Harp.Instrument
end OAI.NumberTheory.RankCircuits
