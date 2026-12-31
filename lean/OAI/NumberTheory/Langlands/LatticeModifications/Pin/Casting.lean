module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Turn
public import OAI.NumberTheory.Langlands.Fr.Shell
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower

/-!
# Pin cast to exact offers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Digit Real Fr Traj FieldSetup Rates _root_.MeasureTheory

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {J : Pin} {m : Micro} {u : ℝ}

namespace Cast

variable (A : Cast p ι J m u)

variable [Fr.API p] [RibbonAPI p] [Digit.ShellAPI]

lemma probeFits {x : Knob} (hx : J.Fits x) :
    A.E.Fits A.lo A.hi (A.probe x).t (A.probe x).pay := by
  have hn := hx.nonneg A.op
  have hl := A.lower.mono (hx.le.trans A.le)
  have hu := A.upper.mono (hx.le.trans A.le)
  have h := A.cal hx
  refine ⟨hn,h.window,hl,hu,?_,?_⟩
  · exact gapOn_of_le h.window.valid (hl.path_valid hn)
      (fun v hv => (h.upper v hv).trans ((A.first.mono hx.le).path_le _ _ hv))
  · exact gapOn_of_le (hu.path_valid hn) h.window.valid
      (fun v hv => ((A.last.mono hx.le).path_le _ _ hv).trans (h.lower v hv))

omit [RibbonAPI p] [Digit.ShellAPI] in
lemma base_le : A.base ≤ m.lg ^ 100 := by
  apply le_trans _ A.height
  unfold base
  refine sub_le_sub ?_ le_rfl
  apply SubTo.rate_le _ A.op.cap_pos A.upper.step (A.step_prism.map Ribbon.first)
  apply A.last.trans
  intro v hv
  exact subAt_of_deck_le ((A.fit v hv).last_le_first) _

open scoped Matrix.Norms.Operator
lemma test_heard {x : Knob} (hx : J.Fits x)
    {T : Traj p ι} {d : ℝ} {exact : Prop} (ht : A.Test T d exact) :
    ∃ c, (A.probe x).Heard m u 0 T c ∧
      J.bill A.base d x ≤ c ∧
      (exact → J.bill A.base d x = c) := by
  obtain ⟨T', hT, hb, hl, hu, ha⟩ := ht
  have fit (t) (hn : 0 ≤ t) (hle : t ≤ Rates.span m u) :
      A.E.Fits A.lo A.hi t (A.E.path T'.M t) := by
    have f := hb.bounds.mono hle
    have lo := A.lower.mono hle
    have hi := A.upper.mono hle
    exact ⟨hn,f.path_window hn,lo,hi,(hl.mono hle).path_gap f lo hn,
      (hu.mono hle).path_gap hi f hn⟩
  have hn := hx.nonneg A.op
  have hle := hx.le.trans A.le
  have sn := hn.trans hle
  have clear : (A.probe x).Clear m.coarse (Rates.span m u) T' :=
    ⟨hb, A.lo,A.hi,A.bracket,A.probeFits hx, fit _ sn le_rfl,
      fit _ (div_nonneg sn (by norm_num)) (half_le_self sn)⟩
  refine ⟨_,⟨T',1,hT,by simp,clear,rfl⟩,?_⟩
  let z := (A.probe x).pay ⊔ A.E.path T'.M x.h
  have hz : A.E.geom.valid z :=
    A.E.geom.valid_sup (A.probeFits hx).window.valid (fit _ hn hle).window.valid
  let c := fun v => exp v * (fiber p (DA p A.E.Rel)).cost (z v)
  have intc : IntegrableOn c (slit p) := integrable_cost hz
  have eq : A.E.geom.cost z = ∫ v in slit p, c v := cost_shellOn hz

  let b := min (x.a+d) x.b
  let f := fun v => fare A.E.g (A.prism v).first
  let k := Fr.rate A.E.g (fun v => (A.prism v).first)
  let bill := fun v => x.h * f v + b * J.pitch p v
  have hf : Totals p f k := by
    have hi := integrable_deg (A.step_prism.map Ribbon.first)
    have hj : IntegrableOn (fun _ => (deg (rat A.E.g) : ℝ)) (slit p) :=
      integrable_deg (StepOn.const _)
    refine ⟨hi.sub hj,?_⟩
    unfold k Fr.rate
    rw [← height_const]
    exact integral_sub hi hj
  have ht : Totals p bill (x.h*k + b*J.width) :=
    (hf.mul _).add ((totals_pitch A.op A.short).mul _)
  have point (v) (hv : v ∈ slit p) : bill v ≤ c v ∧ (exact → bill v = c v) := by
    obtain ⟨h,h'⟩ := A.point_cost hx hv (hl.mono hle v hv) (fun hon => ha v hv _ hon)
    have ev : bill v = exp v * ((x.h * exp (-v))*f v + J.pitch p v * b * exp (-v)) := by
      rw [exp_neg]
      unfold bill
      field_simp
    rw [ev]
    exact ⟨mul_le_mul_of_nonneg_left h (exp_pos _).le, fun he => congrArg (exp v * ·) (h' he)⟩
  have e : J.bill A.base d x = (∫ v in slit p, bill v) - A.E.base*x.h := by
    rw [ht.eq]
    change (k - A.E.base)*_ + J.width*b = _
    ring
  rw [e,show (A.probe x).fee T' = A.E.geom.cost z - A.E.base*x.h from rfl,eq]
  constructor
  · exact sub_le_sub (setIntegral_mono_on ht.int intc measurableSet_Ioc
      (fun v hv => (point v hv).1)) le_rfl
  · exact fun he => congrArg (· - _) (setIntegral_congr_fun measurableSet_Ioc
      (fun v hv => (point v hv).2 he))

end Cast

theorem casting (hF : ∀ p : Nat.Primes, Fr.API p)
    (hR : ∀ p : Nat.Primes, RibbonAPI p) [Digit.ShellAPI] : Casting where
  offer {F _ _ S p _ _ _ _ _ _ _ _ _ _ _ _ _ A} h := by
    have := hF p
    have := hR p
    exact ⟨{
      E := A.E
      base := A.base
      le := A.base_le
      ask := A.probe
      time _ := rfl
      pair hx hy := ⟨_,_, A.bracket,A.probeFits hx,A.probeFits hy⟩
      normSq := A.probe_norm
      sq := A.probe_sq
      heard {_} hx {_} hd hp {_} hy he := A.test_heard hx (h _ hd hp _ hy he)
    }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
