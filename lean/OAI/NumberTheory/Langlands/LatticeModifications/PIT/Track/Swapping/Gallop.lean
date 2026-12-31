module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.Swapping.Race

/-!
Cube assay carried across trail
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track.Swapping

open Supply Sack Cube Tariff Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {x : Qty} {T A B : I → Tokens} {m n : I → Marker} {E : Battery M}

variable {l : ℕ} {Y : Fin l → I → Tokens} {need : Vtx l → Prop}

abbrev Rows (E : Battery M) (Y : Fin l → I → Tokens) (a : Sack M) :=
  ∀ v, Rolls a E (fill Y v)

abbrev trCopy {a : Sack M} (r : ∀ i, Vtx l → Slip M i) : Rows E Y a :=
  fun v => copy (fun i => r i v)

def Test (s : Station I) (P Q : Vtx l → Plate p) (f : ∀ j, Op (Y j) E)
    (k : ℕ) (a : Sack M) (r : Rows E Y a) :=
  (dust s p).Thin fun i => gap _
    (fun v w e => (ride a (f e.step.choose) (fill Y v) (fill Y w)).map p i)
    (fun v => (P v).claim (r v) i)
    (fun v => (Q v).claim (r v) i) k

abbrev Range (need : Vtx l → Prop) (k) :=
  ∀ v, k ≤ level v + 1 → level v ≤ k + 1 → need v

variable {P Q : Vtx l → Plate p} (f : ∀ j, Op (Y j) E)

theorem test_copy (o : ∀ i, (p i).Full)
    (t : ∀ v, need v → ∀ᶠ i in s.U.f, Touch A (fill Y v) i)
    (j : patches s Y)
    {k} (c : Range need k) (r) :
    Read s P Q f A m r k ↔
    Test s P Q f k (camel M s A m) (trCopy r) := by
  apply gauge o
  have u : ∀ᶠ i in s.U.f, ∀ v, need v → Touch A (fill Y v) i :=
    eventually_all.mpr fun v => eventually_all.mpr (t v)
  have b : ∀ᶠ i in s.U.f, ∀ v z (e : Edge v z),
      deg (fill Y v i) + deg (Y e.step.choose i) = deg (fill Y z i) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun e => j e
  filter_upwards [u,b] with i u b w
  have g := (o i).toGood.bright
  refine Fuse.Seam.gap_iso_on need (fun v h => (chart s m E (u v h)).lapel w) ?_ ?_ ?_ k c
  · exact fun v z h l e =>
      rideArrow w (f e.step.choose) (u v h) (u z l) (b v z e)
  · exact fun v h => copy_cut w g (P v) (u v h) (fun i => r i v)
  · exact fun v h => copy_cut w g (Q v) (u v h) (fun i => r i v)

variable [Serre.Available.{0}]

theorem gallop (h : Road s p T) (a : Steppe s x T A m) (b : Steppe s x T B n)
    (one : RankOne M s.U E) (j : patches s Y)
    (u : ∀ v, need v → Inv s x T (P v) (fill Y v))
    (z : ∀ v, need v → Inv s x T (Q v) (fill Y v))
    {k} (c : Range need k)
    {r t} (hr : Receives s need A Y r) (ht : Receives s need B Y t) :
    Read s P Q f A m r k ↔ Read s P Q f B n t k := by
  have ua v hv := touch a (u v hv)
  have ub v hv := touch b (u v hv)
  rw [test_copy f h.full ua j c, test_copy f h.full ub j c]
  obtain ⟨reg,bank,free⟩ := room s (J := Vtx l × Vtx l × Fin l) (fun d => f d.2.2)
    (fun d => fill Y d.1) (fun d => fill Y d.2.1)
  refine (along (h.trail a b bank)
    (fun _ d => ∀ v, need v → Receipts.Valid s.U (d v))
    (Test s P Q f k)
    (fun _ o => ⟨fun _ => Office.forms M _,fun v hv => validForms h one o (u v hv)⟩)
    ?_).2.2 (trCopy r) (trCopy t)
      (fun v hv => copies (ua v hv) (hr v hv))
      (fun v hv => copies (ub v hv) (ht v hv))
  intro _ _ d n o l r t hr ht
  unfold Test
  refine Fog.mobile_gap need (fun v => (d.wr (.word (fill Y v) E)).map p) ?_ ?_ ?_ k c
  · exact fun v hv => moves h one n o l (u v hv) (hr v hv) (ht v hv)
  · exact fun v hv => moves h one n o l (z v hv) (hr v hv) (ht v hv)
  · exact fun v w _ _ e => (free (v,w,e.step.choose)).square l p

theorem across (h : Road s p T) (a : Steppe s x T A m) (b : Steppe s x T B n) :
    Across s p x T A B m n where
  edge f _ _ _ _ one u z hr ht hv hw := by
    have eqv := run h a b f one u z (.of_forall fun i => by rw [deg_empty,zero_add])
      ((add_empty (A := A)).symm ▸ hr) ht
      ((add_empty (A := B)).symm ▸ hv) hw
    rw [add_empty,add_empty] at eqv
    exact eqv.mp
  layer f _ _ _ _ one j u z c hr ht := (gallop f h a b one j u z c hr ht).mp

theorem swaps (h : Aboard s p) (j : HorizontalLaw s M) (g : s.pad = 0) :
    Swaps s p :=
  fun u o => across ⟨h,u,o,j,g⟩

end Track.Swapping

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
