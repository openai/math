module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel.WheelYear
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.KiteMill
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Bonus

/-!
# Year lamps

Zero-loss estimates on Wheel slices pass through arbitrary cell-area
rescaling. For flying kites after rescaling, use plain Year anchor to
pay the *swarm budgets* and Wheel anchor to prove the tape losses small
after rescaling. Both applications use the very same year-local Mill.
Thus for instance we avoid uniform-in-area lower bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel

open PIT Supply Filter
open scoped Topology Ac

variable {I : Type} {R : Turret} {s : Station I} {M : Machine I}

variable {L : Lamps M} {q : ℚ}

/-- Outer area family. -/
structure Areas (R : Turret) where
  area : R.T → ℝ
  pos : ∀ t, 0 < area t

abbrev scaled (a : Areas R) (L : Lamps M) : Lamps (R.machine M) :=
  fun y => { L y.2 with
    factor := (L y.2).factor / a.area y.1
    pos := div_pos (L y.2).pos (a.pos _)
  }

variable {a : Areas R}

abbrev plate (P : Plate (scaled a L)) (t : R.T) : Plate L :=
  fun i => P (t,i)

theorem nu (t : R.T) (i : I) (X) :
    (scaled a L (t,i)).ν X = (L i).ν X / a.area t :=
  div_mul_eq_mul_div _ _ _

theorem full {t : R.T} {i} (h : (L i).Full) : (scaled a L (t,i)).Full where
  rich := h.rich
  unit_pos := by
    unfold Lamp.unit
    rw [nu]
    exact div_pos h.unit_pos (a.pos t)
  wr := h.wr
  flat := h.flat
  supply := h.supply
  spread := h.spread
  runs := h.runs
  roof := h.roof

theorem transfer {V : UFrame I} {f : R.Year I → ℝ}
    (h : ∀ᶠ t in R.U.f, Tendsto (fun i => f (t,i)) V.f (𝓝 0)) :
    Tendsto f (R.frame V).f (𝓝 0) :=
  fun _ hx => (UFrame.eventually_prod _).mpr (h.mono fun _ e => e.eventually hx)

variable {X : ∀ y, (scaled a L y).C}

theorem thin (h : ∀ᶠ t in R.U.f, Thin s L (fun i => X (t,i))) :
    Thin (withPad R s q) (scaled a L) X := by
  apply transfer
  filter_upwards [h] with t ht
  unfold Thin at ht
  simpa only [nu,zero_div] using ht.div_const (a.area t)

theorem small_slice {t : R.T} {m}
    (h : Small s L (m ∘ Prod.mk t) (fun i => X (t,i))) :
    Tendsto (fun i => (scaled a L (t,i)).ν (X (t,i)) / (withPad R s q).unit m (t,i))
      s.U.f (𝓝 0) := by
  unfold PIT.Small at h
  simp only [nu]
  have g := h.div_const (a.area t)
  simp only [zero_div] at g
  refine g.congr' (Eventually.of_forall fun i => ?_)
  exact div_right_comm ..

theorem small {m}
    (h : ∀ᶠ t in R.U.f, Small s L (m ∘ Prod.mk t) (fun i => X (t,i))) :
    Small (withPad R s q) (scaled a L) m X :=
  transfer (h.mono fun _ e => small_slice e)

theorem scarce {m n}
    (h : ∀ᶠ t in R.U.f, Small s L (m ∘ Prod.mk t) (fun i => X (t,i))) :
    Pillar.Scarce (withPad R s q) (scaled a L) (n ∘ Prod.fst) m X := by
  apply transfer
  filter_upwards [h] with t ht
  have g := (small_slice (q:=q) (a:=a) (X:=X) ht).const_mul ((n t : ℝ)+1)
  rwa [mul_zero] at g

variable {P Q : Plate (scaled a L)} {x y : Qty}
variable {p r : Batch (R.machine M).N} {f : Tape (R.machine M) p r}

theorem neutral (h : ∀ᶠ t in R.U.f, (tape f t).Neutral s L) :
    f.Neutral (withPad R s q) (scaled a L) :=
  ⟨thin (h.mono fun _ => And.left),thin (h.mono fun _ => And.right)⟩


private theorem claim {u : Receipts (R.machine M) p} {t : R.T} {i} :
    (plate P t).claim (slips u t) i = P.claim u (t,i) :=
  rfl

theorem sends (h : ∀ᶠ t in R.U.f, (tape f t).Sends s (plate P t) (plate Q t)) :
    f.Sends (withPad R s q) P Q := by
  intro u v hu hv
  apply thin
  filter_upwards [h,slips_valid hu,slips_valid hv] with _ e u v
  have b := e _ _ u v
  unfold Subtle at b
  simp only [claim] at b
  exact b

theorem fills (h : ∀ᶠ t in R.U.f, (tape f t).Fills s (plate P t) (plate Q t)) :
    f.Fills (withPad R s q) P Q := by
  intro u v hu hv
  apply thin
  filter_upwards [h,slips_valid hu,slips_valid hv] with _ e u v
  have b := e _ _ u v
  unfold Subtle at b
  simp only [claim] at b
  exact b

theorem tight (g : 0 ≤ s.pad) (l : q < s.pad)
    (h : ∀ᶠ t in R.U.f, Tight s x y (plate P t) (plate Q t)) :
    Tight (withPad R s q) x y P Q := by
  intro _ _ d e f
  apply sends
  filter_upwards [h,swarm g l d,swarm g l e] with _ k b c
  exact k b c _

variable {Y : R.Year I → Tokens} {c : Coins (R.machine M) Y}

theorem vacant (h : ∀ᶠ t in R.U.f, Vacant s L (coin c t)) :
    Vacant (withPad R s q) (scaled a L) c := by
  intro A m r d hd w b
  constructor <;> apply small <;> filter_upwards [h,burst w,fits b] with _ e u v
  · exact (e _ _ _ _ hd u v).1
  · exact (e _ _ _ _ hd u v).2

theorem signed {t : R.T} {i A} {u : Slip (R.machine M) (t,i)} :
    (plate P t).signed i A (slip u) = P.signed (t,i) A u :=
  rfl

theorem covered (g : s.Adjusted) (l : q < s.pad)
    (h : ∀ᶠ t in R.U.f, Covered s x (plate P t) (coin c t)) :
    Covered (withPad R s q) x P c := by
  intro A m b _ d _ u v hu hv
  apply small
  filter_upwards [h,mark g l b,fits d,auth hu,auth hv] with _ e a f r t
  have k := e _ _ a.1 a.2 f _ _ r t
  simp only [signed] at k
  exact k

variable {k : Kite.Mill}

/-- Lifting of the kite provider commutes with taking Wheel slices.
Transfer any rig invariant that passes to the limit, optionally using an
auxiliary invariant at the Year level. -/
private theorem rig {u v : Stamp (R.machine M)} {b : Region (R.machine M)}
    {Z W : ∀ {i j}, Tape (R.machine M) i j → Prop}
    (Z' : R.T → ∀ {i j}, Tape M i j → Prop)
    (h : ∀ᶠ t in R.U.f, (k.provider s M (stamp u t) (stamp v t) (fun i => b (t,i))).Rig (Z' t))
    (w : (k.provider (withPad R s q) _ u v b).Rig W)
    (g : ∀ {i j} (f : Tape (R.machine M) i j), W f → (∀ᶠ t in R.U.f, Z' t (tape f t)) → Z f) :
    (k.provider (withPad R s q) _ u v b).Rig Z :=
  ⟨g _ w.1 (h.mono fun _ e => e.1),
   g _ w.2.1 (h.mono fun _ e => e.2.1),
   g _ w.2.2.1 (h.mono fun _ e => e.2.2.1),
   g _ w.2.2.2 (h.mono fun _ e => e.2.2.2)⟩

theorem lifts (g : 0 ≤ s.pad) (l : q < s.pad)
    (h : ∀ᶠ t in R.U.f, Kite.Lifts s (k.provider s M) x (plate P t)) :
    Kite.Lifts (withPad R s q) (k.provider (withPad R s q) _) x P := by
  intro u v b e z c d j i
  refine rig (W:=fun _ => True)
    (fun t {_ _} f => (f.wr (lot c t)).Fills s (plate P t) (plate P t)) ?_
    ⟨trivial,trivial,trivial,trivial⟩ (fun _ _ h => fills h)
  filter_upwards [h, balanced e, burst z, draftable g l d, payload j, payload i]
    with t e' h₁ h₂ h₃ h₄ h₅
  exact e' _ _ _ h₁ h₂ _ h₃ h₄ h₅

theorem flies (g : 0 ≤ s.pad) (l : q < s.pad)
    (h : Kite.Flies s L (k.provider s M))
    (y : Kite.Flies (withPad R s q) (plain R L) (k.provider (withPad R s q) _)) :
    Kite.Flies (withPad R s q) (scaled a L) (k.provider (withPad R s q) _) where
  support := y.support
  firm e z x c d j i := by
    refine rig (fun t {u v} f => Swarm s x (u.mul (lot c t)) ∧ Swarm s x (v.mul (lot c t)) ∧
        (f.wr (lot c t)).Neutral s L) ?_ (y.firm e z x c d j i) ?_
    · filter_upwards [balanced e, burst z, draftable g l d, payload j, payload i] with t b m n o p
      exact h.firm b m x _ n o p
    · exact fun _ w a => ⟨w.1,w.2.1,neutral (a.mono fun _ e => e.2.2)⟩

theorem anchor (l : q < s.pad) (h : Anchor s L (k.provider s M))
    (y : Anchor (withPad R s q) (plain R L) (k.provider (withPad R s q) _)) :
    Anchor (withPad R s q) (scaled a L) (k.provider (withPad R s q) _) where
  toAdjusted := y.toAdjusted
  full _ := full (h.full _)
  flies := flies h.pad l h.flies y.flies
  clears _ b := vacant ((credit b).mono fun _ e => h.clears _ e)

theorem protect (g : s.Adjusted) (l : q < s.pad)
    (h : ∀ᶠ t in R.U.f, Protected s (k.provider s M) x (plate P t)) :
    Protected (withPad R s q) (k.provider (withPad R s q) _) x P where
  tight := tight g.pad l (h.mono fun _ e => e.tight)
  lifts := lifts g.pad l (h.mono fun _ e => e.lifts)
  covers _ b := covered g l ((h.and (credit b)).mono fun _ e => e.1.covers _ e.2)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel
