module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Dancer.Recital.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Dancer.Laces
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Rental

/-!
# Stage moves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal MeasureTheory Set
open scoped Pointwise Topology


open Strings Supply

namespace Dancer

variable {I : Type} {g : I → Gear} {U : UFrame I}
  {X Y Z : Wire g} {ι : Type} [Fintype ι]
  {Q : Aperture ι} {x : Dancer ι U X} {y : Dancer ι U Y} {z : Dancer ι U Z}
  {f : Pair X Y Z} {m : I → ℝ} {v : ι → ℝ}

variable [Serre.Available.{0}] {S : Set (ι → ℝ)} {G e : ℝ} {rad : Finset Badges → ℕ → ℝ}

lemma Recital.plays (r : y.Recital Q v) (b : Beat Q f x y z m)
    {a d T} (ha : x.Band S a) (hd : z.Gate T rad d)
    (he : 0 < e) :
    ∀ᶠ j in r.world.f, Kiln.Plays (a j.2) (d j.2).toScreen
      (Palet.plug (r.play j).val (f j.2)) (e * m j.2) := by
  filter_upwards [
    r.hit b he ha.cut hd.cut (fun _ _ _ => mem_univ _),
    r.hit b he ha.base hd.base (fun _ h _ => h.elim)] with j h k
  exact ⟨h,k⟩


lemma Recital.side {j : ι} (r : y.Recital Q (tip j G)) (b : Beat Q f x y z m)
    {a d} (ha : x.Band univ a) (hd : z.Gate (lane j G) rad d)
    (he : 0 < e) :
    ∀ᶠ j in r.world.f, Kiln.Side (a j.2) (d j.2).toScreen
      (Palet.plug (r.play j).val (f j.2)) (e * m j.2) := by
  filter_upwards [r.plays b ha hd he,
    r.hit b he ha.cut hd.off (fun _ _ hs => lane_side _ hs),
    r.find b he ha.cut hd.base ha.base (fun _ _ _ hn => hn.elim)] with _ p l s
  exact ⟨p, l, s⟩



lemma Recital.strike {t : Tuning} {J : Finset Badges} {j : Badges} {k i}
    (r : y.Recital Q (tip i (t.shift j k))) (b : Beat Q f x y z m)
    {a d} (ha : x.Rail S t a) (hd : z.Gate S (t.radius x.panel.B j) d)
    (wm : t.Warm J) (hj : j ∈ J) (le : k ≤ (t.arity j : ℕ))
    (safe : SafeTip S x.panel.B (t.debt J) i) (he : 0 < e) :
    ∀ᶠ l in r.world.f, Strike (a l.2) (d l.2) J j k
      (Palet.plug (r.play l).val (f l.2)) (e * m l.2) := by
  have pos := wm _ hj
  let sets := J.powerset.filter fun V => j ∈ V
  let src (V : sets) := if k = 0 then S else stripe S x.panel.B (t.debt V)
  have entrance (V : sets) : x.Plays (src V) (fun l => (a l).fromCut V k) := by
    by_cases h : k = 0
    · simpa only [src, Stair.fromCut, ite_eq_left h] using ha.cut
    · simpa only [src, Stair.fromCut, ite_eq_right h] using ha.strip V
  have safeSrc (V : sets) (u) (hn : u ∈ src V) :
      u ∈ S ∧ u + tip i (t.shift j k) ∈ S := by
    unfold src at hn
    split at hn
    · subst k; rw [Tuning.shift_zero, tip_zero, add_zero]; exact ⟨hn,hn⟩
    · have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp V.prop).1
      exact ⟨stripe_sub hn, safe _ (wm.debt_le sub) _ _ hn⟩
  have falls (V : sets) := r.find b he (entrance V) (hd.targetK V k)
    (ha.strip (V.val.erase j)) (fun u hu hx => stripe_low i (safeSrc V u hu).1 hx
      (safeSrc V u hu).2 (Tuning.shifts pos le).1)
  have detect (V : sets) := r.find b he (entrance V) hd.off ha.base
    (fun u hu _ hn => (hn (safeSrc V u hu).2).elim)
  have later (V : sets) := eventually_all.mpr fun n : Fin k =>
    r.hit b he (ha.strip V) (hd.targetK V n) (fun _ hs _ =>
      stripe_high i hs (Tuning.separates pos (Finset.mem_filter.mp V.prop).2 n.isLt _))
  have mem (V) (sub : V ⊆ J) (h : j ∈ V) : V ∈ sets :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, h⟩
  filter_upwards [r.plays b ha.toBand hd he, eventually_all.mpr falls,
    eventually_all.mpr detect, eventually_all.mpr later] with _ p f d l
  exact ⟨p, fun sub h => f ⟨_,mem _ sub h⟩, fun sub h => d ⟨_,mem _ sub h⟩,
    fun sub h n lt => l ⟨_,mem _ sub h⟩ ⟨n,lt⟩⟩

lemma Beat.tickets [SemiRotorKit.{0,0}] (b : Beat Q f x y z m) (on : ∀ᶠ i in U.f, (g i).On)
    {t : Tuning} {J : Finset Badges} {j : Badges} {i a d}
    (ha : x.Rail S t a) (hd : z.Gate S (t.radius x.panel.B j) d)
    (wm : t.Warm J) (hj : j ∈ J) (w : y.panel.B = t.width j)
    (safe : SafeTip S x.panel.B (t.debt J) i) (he : 0 < e) :
    ∀ᶠ l in U.f, Tickets (g l).g (a l) (d l) J j (t.arity j) (f l) (e * m l) := by
  unfold Tickets
  apply (eventually_all_finite (Set.finite_le_nat (t.arity j))).mpr
  intro k le
  have pos := wm _ hj
  have bounds := Tuning.shifts pos le
  obtain ⟨r⟩ := exists_recital (y := y) on Q
    (tip_in i y.panel.B_pos bounds.1 (bounds.2.trans_eq w.symm))
  exact r.win (r.ready.and (r.strike b ha hd wm hj le safe he))

end Dancer
end OAI.NumberTheory.Langlands.LatticeModifications.Hum
