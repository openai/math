module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Endorse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Semaphore.GapPulse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff.TariffFoot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TariffJar
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Unary payments

Pulses backed by coin payment on all marked contexts plus
mono and epi tests on actual signed prices yield orders.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube Tariff Filter Topology
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}

namespace Semaphore

open CategoryTheory.Langlands

variable {Y : I → Tokens} {p : Lamps M}

/-- The kicks. -/
abbrev beam (p : Lamps M) (g : Coins M Y) (A : I → Tokens) :=
  fun i => PIT.kick p (g i) (A i)

section
variable {X Z : ∀ i, (p i).C}

structure Sharp (s : Station I) (m : I → Marker) (f : ∀ i, Mor (X i) (Z i))
    (U V : ∀ i, Sb (X i)) (H L : ∀ i, Sb (Z i)) : Prop where
  mono : Ble s p m (fun i => U i ⊓ (f i).pull (L i)) V
  epi : Ble s p m H (fun i => L i ⊔ (f i).push (U i))

end

section
variable [AddCommGroup D]

/-- Word geometry of a signal. -/
structure Lane (s : Station I) (fee : Entry I D) (Y : I → Tokens) : Prop where
  nonneg : 0 ≤ fee.width
  tag : WordTag s Y fee
  allowed : Allowed s.U s.K s.F Y
  use : s.Open Y

structure Signal (s : Station I) (d : Duplex p D) (h : Heading D ι)
    (fee : Entry I D) (g : Coins M Y) : Prop where
  lane : Lane s fee Y
  raises : d.Raises fee.width fee.yaw
  pay {x a A m r t} : d.zone x a → Site s x A m → Fits s A m Y →
    Auth s A r → Auth s (addenda A Y) t → ∀ c,
    Ble s p m
      (fun i => (beam p g A i).push (note (d.cut a c) A r i))
      (note (d.cut (a + fee.yaw) c) (addenda A Y) t)
  sharp {x a A m r t} : h.live x a → h.live (x+fee.width) (a+fee.yaw) →
    Site s x A m → Fits s A m Y →
    Auth s A r → Auth s (addenda A Y) t →
    Sharp s m (beam p g A) (note (d.hi a) A r) (note (d.lo a) A r)
      (note (d.hi (a + fee.yaw)) (addenda A Y) t)
      (note (d.lo (a + fee.yaw)) (addenda A Y) t)

end

def ray (g : Coins M Y) : Op Y (fun i => tUnit (M.N i)) :=
  fun i => Payload.carry (M.bench i).A (g i) _

theorem ray_spin (g : Coins M Y) (i) (A) :
    (ray g).spin p i A (A ∪ Y i) =
      (p i).eye.active.wr (PIT.kick p (g i) A) (tUnit _) := by
  rw [PIT.kick,← Bench.Eye.map_wr]
  exact congrArg (p i).eye.map (Payload.act_carry ..)

theorem ray_car (f : Pulse M Y) (v : Viewer M) (i) :
    (ray (Pulse.coin f v)).asCar i = Pulse.car f i (v.mask i) := by
  unfold Op.asCar Pulse.car
  apply congrArg Car.mk
  unfold Op.val ray Payload.carry Pulse.coin
  let e := (M.bench i).F.iso (tLUnit (M.V i (Y i)))
  apply e.hom_isIso.cancel_right.mp
  change _ ≫ₐ (M.bench i).F.map (tLUnit _).hom = _ ≫ₐ (M.bench i).F.map (tLUnit _).hom
  simp only [Mor.seq_assoc]
  erw [← AF.map_seq, tBraid_tLUnit, Active.wr_unit,← Mor.seq_assoc,
    ← AF.map_seq,tLUnit_tUnit,IsoA.inv_hom,AF.map_aid,Mor.aid_seq,
    ← AF.map_seq,IsoA.inv_hom,AF.map_aid,Mor.seq_aid]

theorem exec (f : Pulse M Y) (v : Viewer M) :
    Executes s (Pulse.motion f) v (Y := fun _ => Y) (fun _ => ray (Pulse.coin f v)) := by
  refine .of_forall fun i a b e => ?_
  have t : Step a b 0 := (Subsingleton.elim e.step.choose 0) ▸ e.step.choose_spec
  refine ⟨?_,?_⟩
  · simp [Pulse.motion,t.src,t.tgt]
  erw [ray_car f v i]
  simp [Pulse.motion,t.src,t.tgt]
  rfl

abbrev singleY (Y : I → Tokens) := fun _ : Fin 1 => Y

theorem one_full : PIT.full (singleY Y) = Y := by
  funext i; simp [PIT.full,singleY]

theorem one_fill (a : Vtx 1) (i) :
    fill (singleY Y) a i = if a 0 then Y i else ∅ := by
  cases h : a 0 <;> simp [fill,singleY,Finset.filter_singleton,h]

theorem radii {fee : Entry I D} (f : Pulse M Y) (k : Lane s fee Y) :
    Radii s (Pulse.motion f) fee (singleY Y) where
  nonneg := k.nonneg
  approaches := k.tag.approaches
  disj := .of_forall fun _ _ _ e => (e (Subsingleton.elim ..)).elim
  pay _ := k.tag.width
  gain := .of_forall fun i a => by
    rw [one_fill]
    cases h : a 0 <;> simp [Pulse.motion,h,deg_empty]

variable {g : Coins M Y} (w : ∀ i, (p i).Full)

include w

private theorem ray_pay (A : I → Tokens) (P Q : Plate p) (r t) (m)
    (k : Ble s p m (fun i => (beam p g A i).push (note P A r i)) (note Q (addenda A Y) t)) :
    Ble s p m
      (fun i => ((ray g).spin p i (A i) (A i ∪ Y i)).push
        (P.signedWr i (A i) (r i) (tUnit _)))
      (fun i => Q.signedWr i (A i ∪ Y i) (t i) (tUnit _)) := by
  refine Ble.tiny_of k (.of_forall fun i => ?_)
  change _ ≤ (p i).gap _ _ / _
  dsimp only [Plate.signedWr]
  erw [ray_spin, ← (w i).bright.wr_push,(w i).toGood.tariff,Bench.rank_unit,mul_one]

omit w in
private theorem bound_small {m : I → Marker} {X : ∀ i, (p i).C}
    {d : I → ℝ} (h : Tendsto (fun i => d i / s.unit m i) s.U.f (𝓝 0))
    (k : ∀ i, (p i).ν (X i) ≤ d i) : Small s p m X :=
  squeeze_zero
    (fun i => div_nonneg ((p i).ν_nonneg _) ((s.s i).unit_pos _).le)
    (fun i => div_le_div_of_nonneg_right (k i) ((s.s i).unit_pos _).le) h

private theorem ray_cube (P Q : Vtx 1 → Plate p) (A : I → Tokens) (m)
    (r : ∀ i, Vtx 1 → Slip M i)
    (k : Sharp s m (beam p g A)
      (note (P red) A (fun i => r i red)) (note (Q red) A (fun i => r i red))
      (note (P blue) (addenda A Y) (fun i => r i blue))
      (note (Q blue) (addenda A Y) (fun i => r i blue))) (j : ℕ) :
    Small s p m (fun i => toothSigned P Q (Y:=singleY Y) (fun _ => ray g)
      i (fun v => A i ∪ fill (singleY Y) v i) (r i) j) := by
  have e : (fun i v => A i ∪ fill (singleY Y) v i) =
      (fun i v => if v 0 then A i ∪ Y i else A i) := by
    funext i v
    rw [one_fill]
    split
    · rfl
    · exact Finset.union_empty _
  have eq (i) := congrFun e i
  simp only [eq]
  match j with
  | 0 =>
    refine bound_small k.mono (fun i => (stop_gap ..).trans ?_)
    dsimp only [Plate.signedWr]
    erw [ray_spin g i (A i), ← (w i).bright.wr_pull, ← (w i).bright.wr_inf,
      (w i).toGood.tariff,Bench.rank_unit,mul_one]
    exact le_rfl
  | 1 =>
    refine bound_small k.epi (fun i => (go_gap ..).trans ?_)
    dsimp only [Plate.signedWr]
    erw [ray_spin g i (A i), ← (w i).bright.wr_push, ← (w i).bright.wr_sup,
      (w i).toGood.tariff,Bench.rank_unit,mul_one]
    exact le_rfl
  | j+2 =>
    exact bound_small k.epi (fun i => (quiet_gap ..).le.trans ((p i).ν_nonneg _))

variable [AddCommGroup D] {d : Duplex p D} {h : Heading D ι} {fee : Entry I D}

theorem runs (k : Signal s d h fee g) :
    RunsFee s s.Open d h fee.width fee.yaw (Y:=singleY Y) (fun _ => ray g) where
  raises := k.raises
  pay z _ c A m h o f r t ur ut :=
    ray_pay w A _ _ r t m (k.pay z ⟨h,o⟩ f ur ut c)
  cube x a z A m h o f r u := by
    rw [one_full] at f
    refine ray_cube w _ _ A m r ?_
    rw [red_zero,blue_one,zero_smul,one_smul,add_zero]
    refine k.sharp (by simpa [red_zero] using z red) (by simpa [blue_one] using z blue)
      ⟨h,o⟩ f ?_ ?_
    · simpa [one_fill,red] using u red
    · simpa [one_fill,blue] using u blue

omit w in
theorem Signal.pulses {o : Office M D} (f : Pulse M Y)
    (k : Signal s o.duo h fee (Pulse.coin f o.toViewer))
    (w : ∀ i, (o.lamp i).Full) :
    (o.orders s s.Open h).Pulses s.U fee f :=
  fun _ e => Endorsed.reframe
    ⟨singleY Y,radii f k.lane,by rw [one_full]; exact k.lane.allowed,
      by rw [one_full]; exact k.lane.use, fun _ => ray (Pulse.coin f o.toViewer),
      exec f o.toViewer,runs w k⟩
    (e.mono fun _ h => h.symm)

end Semaphore

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
