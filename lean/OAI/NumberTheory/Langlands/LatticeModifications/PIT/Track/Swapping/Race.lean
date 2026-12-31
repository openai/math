module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.Swapping.Rider

/-!
Edge assay carried across trail
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track.Swapping

open Supply Sack Cube Tariff Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {x : Qty} {T A B X Y Z : I → Tokens} {m n : I → Marker} {E : Battery M}

theorem gauge (l : ∀ i, (p i).Full)
    {U V : ∀ i, (p i).C}
    (h : ∀ᶠ i in s.U.f, ∀ w : (p i).eye.Power, Nonempty (IsoA
      ((Lamp.mixer w (fun _ : Unit => Spin.reserve M s m i)).fuse.obj (fun _ => U i))
      (V i))) :
    (stampGauge s p m).Thin U ↔ (dust s p).Thin V := by
  unfold Fog.Thin
  apply tendsto_congr'
  filter_upwards [h] with i e
  obtain ⟨w⟩ := (l i).runs
  obtain ⟨e⟩ := e w
  change (p i).ν (U i) / s.unit m i = (p i).ν (V i) / 1
  rw [← Lamp.ν_iso _ e,(l i).mix_ν,Fintype.sum_unique,Spin.rank_reserve,div_one,div_eq_mul_inv]

def Run (s : Station I) (P Q : Plate p) (f : Op Y E) (X Z : I → Tokens) (a : Sack M)
    (d : Rolls a E X) (e : Rolls a E Z) :=
  (dust s p).Blur (fun i => ((ride a f X Z).map p i).push (P.claim d i)) (Q.claim e)

variable {P Q : Plate p}

theorem run_copy (l : ∀ i, (p i).Full) (f : Op Y E)
    (e : ∀ᶠ i in s.U.f, Touch A X i)
    (d : ∀ᶠ i in s.U.f, Touch A Z i)
    (k : ∀ᶠ i in s.U.f, deg (X i) + deg (Y i) = deg (Z i)) (r t) :
    Reach s P Q f (addenda A X) (addenda A Z) m r t ↔
    Run s P Q f X Z (camel M s A m) (copy r) (copy t) := by
  apply gauge l
  filter_upwards [e,d,k] with i e d k w
  have g := (l i).toGood.bright
  exact ((rideArrow (p := p) (m := m) (s := s) w f e d k).push
    (copy_cut w g P e r)).defect_iso (copy_cut w g Q d t)

theorem run [Serre.Available.{0}] (h : Road s p T) (a : Steppe s x T A m) (b : Steppe s x T B n)
    (f : Op Y E) (k : RankOne M s.U E)
    (u : Inv s x T P X) (z : Inv s x T Q Z)
    (j : ∀ᶠ i in s.U.f, deg (X i) + deg (Y i) = deg (Z i))
    {r t v w}
    (hr : Auth s (addenda A X) r) (ht : Auth s (addenda A Z) t)
    (hv : Auth s (addenda B X) v) (hw : Auth s (addenda B Z) w) :
    Reach s P Q f (addenda A X) (addenda A Z) m r t ↔
    Reach s P Q f (addenda B X) (addenda B Z) n v w := by
  rw [run_copy h.full f (touch a u) (touch a z) j,
      run_copy h.full f (touch b u) (touch b z) j]
  obtain ⟨r',bank,free⟩ := room s (fun _ : Unit => f) (fun _ => X) (fun _ => Z)
  refine (along (D := fun a => Rolls a E X × Rolls a E Z) (h.trail a b bank)
    (fun _ d => Receipts.Valid s.U d.1 ∧ Receipts.Valid s.U d.2)
    (fun c d => Run s P Q f X Z c d.1 d.2)
    (fun _ o => ⟨(_, _),validForms h k o u,validForms h k o z⟩)
    ?_).2.2 (copy r, copy t) (copy v, copy w)
      ⟨copies (touch a u) hr,copies (touch a z) ht⟩
      ⟨copies (touch b u) hv,copies (touch b z) hw⟩
  intro _ _ _ o q l d e hd he
  unfold Run
  exact (moves h k o q l u hd.1 he.1).edge (moves h k o q l z hd.2 he.2)
    ((free ()).square l p)

end Track.Swapping

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
