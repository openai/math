module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.TubeOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.FareUses
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.ShootTapeOps
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-! Inexpensive old coupons from aux rank matching -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}



variable {U : UFrame I} {v w : Grain M.N}

def Switchback (U : UFrame I) (f : Shoot M v w) :=
  ∃ g : Shoot M w v, (f.seq g).Same U (.id M _) ∧ (g.seq f).Same U (.id M _)

theorem paid_wire {R : Region M} (bank : BankZone U R)
    (e : v.w = w.w)
    (h : ∀ᶠ i in U.f, (M.bench i).rank (v.aux i) = (M.bench i).rank (w.aux i)) :
    ∃ f : Shoot M v w, f.tape.Uses U R ∧ Switchback U f := by
  have j : ∀ᶠ i in U.f,
      ∃ (f : (M.bench i).Arr (v.aux i) (w.aux i)), ∃ g,
        (M.bench i).s.Supports (R i) f ∧ f ≫ₐ g = aid _ ∧ g ≫ₐ f = aid _ := by
    filter_upwards [bank, h] with i a b
    obtain ⟨u,k⟩ := (M.bench i).iso_bank a b
    exact ⟨u.hom, u.inv, k, u.hom_inv, u.inv_hom⟩
  obtain ⟨s,hs,c⟩ := eventually_iff_exists_mem.mp j
  choose! f g t using c
  change ∀ᶠ i in U.f, i ∈ s at hs
  refine ⟨_, wire_uses (f := f) e (hs.mono fun i hi => (t i hi).1),
    Shoot.fromWire M w v e.symm g, ?_, ?_⟩
  all_goals
    filter_upwards [hs] with i hi
    dsimp [Shoot.seq,Shoot.val,Shoot.fromWire]
    erw [Ent.ofEq_seq]

  · erw [(t i hi).2.1]; rfl
  · erw [(t i hi).2.2]; rfl

private theorem tape_stack {f : Shoot M v w} {g : Shoot M w v}
    (h : (f.seq g).Same U (.id M _)) (s x) :
    ∀ᶠ i in U.f, ((f.tape.wl s).wr x).fire i ≫ₐ ((g.tape.wl s).wr x).fire i = aid _ := by
  have k := (((Shoot.tape_same.mpr h).wl s).wr x).fire
  simpa only [Shoot.tape_seq, Tape.wl_seq, Tape.wr_seq, Tape.fire_seq,
    Shoot.tape_id, Tape.wl_id, Tape.wr_id, Tape.fire_id] using k

variable [Serre.Available.{0}]

theorem Switchback.meal {f : Shoot M v w} (h : Switchback U f)
    (L : Lamps M) (s x) : (mealMap U L ((f.tape.wl s).wr x)).IsIso := by
  obtain ⟨_,a,b⟩ := h
  apply mealMap_isIso_of_annual
  filter_upwards [tape_stack a s x, tape_stack b s x] with i c d
  exact (L i).eye.view.map_isIso ⟨_,c,d⟩

theorem Switchback.stroke (a : Tube l H M) {f : Shoot M v w} (h : Switchback a.U f) :
    IsIso (a.stroke f) :=
  a.send_iso _ (Eventually.of_forall fun _ => h.meal ..)

