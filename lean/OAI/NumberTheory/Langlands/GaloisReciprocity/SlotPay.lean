module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Partitioning slot fees

P8 §72.8. Passing to pieces has a cost. We record it and prove its
effect for both arbitrary partition and changing a flag by different
gates on the pieces.
-/

public section
noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky} {S : Static}

namespace Shape

/-- Fee surcharge from including a full prefix, same side. -/
@[expose] def spread (X Y : Shape K) : ℝ :=
  (X.otherMass - Y.otherMass) * Y.mass

/-- Overhead of splitting, i.e., sum of piece costs on top
(including spreads) minus the original cost on top. -/
@[expose] def overhead {ι : Type*} [Fintype ι] (X : Shape K) (Y : ι → Shape K) : ℝ :=
  (∑ i, ((Y i).energy + X.spread (Y i))) - X.energy

theorem Starts.spread_nonneg {X Y : Shape K} (h : Y.Starts X) (e : Y.side = X.side) :
    0 ≤ X.spread Y :=
  mul_nonneg (sub_nonneg.mpr (h.otherMass e)) Y.mass_nonneg

theorem Partition.sum_spread_le {ι : Type*} [Fintype ι] {X : Shape K} {Y : ι → Shape K}
    (m : X.Partition Y) :
    ∑ i, X.spread (Y i) ≤ X.mass * X.otherMass := by
  rw [mul_comm, m.mass_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (sub_le_self _ (Y i).otherMass_nonneg) (Y i).mass_nonneg

end Shape

namespace Fee

theorem bill_sup_le {X : Screen S} (p : Fee X) {A} (u v : X.Cut A) :
    p.bill (u ⊔ v) ≤ p.bill u + p.bill v :=
  (le_add_of_nonneg_right (p.bill_nonneg _)).trans (p.bill_submod u v)

theorem bill_finset_sup_le {X : Screen S} (p : Fee X) {A} {ι : Type*}
    (s : Finset ι) (u : ι → X.Cut A) : p.bill (s.sup u) ≤ ∑ i ∈ s, p.bill (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (p.bill_sup_le ..).trans (by gcongr)

end Fee

namespace Surface.SlotLaw

open MeasureTheory.Langlands

variable {F : Surface K S} (hf : F.SlotLaw) {A B : Alphabet}

include hf

theorem bill_into {X Y : Shape K} (m : Y.Starts X) (e : Y.side = X.side)
    (hY : Y.Regular) (hX : X.Regular) (w : (F.slot Y).Cut A) :
    (F.fee X).bill (F.into m w) =
      (F.fee Y).bill w + ↑(X.spread Y * rk w : ℝ) := by
  have h := hf.xi_into m hY hX w
  rw [xi, xi, hf.len_into m e] at h
  have k := congrArg (· + (↑(X.otherMass * F.len w : ℝ) : EReal)) h
  rw [EReal.sub_add_cancel] at k
  rw [k, sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
  congr 2
  unfold Shape.spread len
  ring

theorem bill_into_top {X Y : Shape K} (m : Y.Starts X) (e : Y.side = X.side)
    (hY : Y.Regular) (hX : X.Regular) :
    (F.fee X).bill (F.into m (⊤ : (F.slot Y).Cut A)) =
      ↑(Y.energy + X.spread Y : ℝ) := by
  rw [hf.bill_into m e hY hX, Fee.bill_top, hf.fee_total hY]
  simp [Shape.spread, mul_assoc, hf.mul_slot_rank]

variable {ι : Type} [Fintype ι] {X : Shape K} {Y : ι → Shape K} (m : X.Partition Y)

theorem sup_into_proj (w : (F.slot X).Cut A) :
    Finset.univ.sup (fun i => F.into (m.mask i).starts ((F.proj m i).cut w)) = w := by
  apply eq_of_forall_ge_iff
  intro v
  rw [Finset.sup_le_iff, (hf.split m).le_iff (x := w)]
  simp only [hf.into_le, proj, res, Finset.mem_univ, forall_const]

theorem bill_le_sum_into (w : (F.slot X).Cut A) :
    (F.fee X).bill w ≤ ∑ i,
      (F.fee X).bill (F.into (m.mask i).starts ((F.proj m i).cut w)) := by
  simpa only [hf.sup_into_proj m] using (F.fee X).bill_finset_sup_le Finset.univ
    (fun i => F.into (m.mask i).starts ((F.proj m i).cut w))

private theorem telescope :
    let p := F.fee X
    let pi := fun i (u : (F.slot X).Cut A) => (F.proj m i).cut u
    let z := fun i u => F.into (m.mask i).starts (pi i u)
    ∀ (s : Finset ι) (u v : (F.slot X).Cut A), u ≤ v →
      (∀ i ∉ s, pi i u = pi i v) →
    (∑ i ∈ s, p.bill (z i u)) + p.bill v ≤
      p.bill u + ∑ i ∈ s, p.bill (z i v) := by
  classical
  intro p pi z s
  induction s using Finset.induction_on with
  | empty =>
    intro u v _ he
    rw [(hf.split m).inj fun i => he i (by simp)]
    simp
  | insert i s hi ih =>
    intro u v huv he
    let w := u ⊔ z i v
    have hz : z i v ≤ v := (hf.into_le ..).mpr le_rfl
    have hwv : w ≤ v := sup_le huv hz
    have unchanged (j) (h : j ≠ i) : pi j w = pi j u := by
      have ht : pi j (z i v) = ⊥ :=
        hf.crop_into_of_apart _ _ (m.apart h) _
      refine (((hf.split m).exact j).sup ..).trans ?_
      change pi j u ⊔ pi j (z i v) = _
      rw [ht, sup_bot_eq]
    have he' (j) (hj : j ∉ s) : pi j w = pi j v := by
      rcases eq_or_ne j i with rfl | h
      · refine le_antisymm ((F.proj m j).monotone hwv) ?_
        exact (hf.into_le ..).mp (show z j v ≤ w from le_sup_right)
      · rw [unchanged j h, he j (by simp [h, hj])]
    have sumEq : (∑ j ∈ s, p.bill (z j u)) = ∑ j ∈ s, p.bill (z j w) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold z
      rw [unchanged j (by rintro rfl; contradiction)]
    have meet : u ⊓ z i v = z i u := by
      have t : pi i u ≤ pi i v := (F.proj m i).monotone huv
      exact (hf.inf_into ..).trans (congrArg _ (inf_eq_left.mpr t))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, sumEq, add_assoc]
    refine (add_le_add le_rfl (ih w v hwv he')).trans ?_
    rw [← add_assoc, add_comm _ (p.bill w), ← add_assoc (p.bill u)]
    exact add_le_add (by rw [← meet]; exact p.bill_submod u (z i v)) le_rfl

variable (hX : X.Regular) (hY : ∀ i, (Y i).Regular)
include hX hY m

theorem overhead_nonneg : 0 ≤ X.overhead Y := by
  apply sub_nonneg.mpr
  have h := hf.bill_le_sum_into m (⊤ : (F.slot X).Cut finiteKit.unit)
  simpa only [Beam.cut_top, Fee.bill_top, hf.fee_total hX,
    hf.bill_into_top _ (m.side _) (hY _) hX, ← ereal_coe_sum, EReal.coe_le_coe_iff] using h

theorem sum_into_le_bill (w : (F.slot X).Cut A) :
    (∑ i, (F.fee X).bill (F.into (m.mask i).starts ((F.proj m i).cut w))) ≤
      (F.fee X).bill w + (X.overhead Y : EReal) := by
  have h := hf.telescope m Finset.univ w ⊤ le_top (by simp)
  simp only [Beam.cut_top, Fee.bill_top, hf.fee_total hX,
    hf.bill_into_top _ (m.side _) (hY _) hX, ← ereal_coe_sum] at h
  rw [Shape.overhead, EReal.coe_sub, sub_eq_add_neg, ← add_assoc]
  rw [← sub_eq_add_neg, EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact h

theorem bill_le_proj (w : (F.slot X).Cut A) :
    (F.fee X).bill w ≤
      (∑ i, (F.fee (Y i)).bill ((F.proj m i).cut w)) + ↑(X.mass * X.otherMass : ℝ) := by
  refine (hf.bill_le_sum_into m _).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr m.sum_spread_le))
  rw [ereal_coe_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [hf.bill_into _ (m.side i) (hY i) hX]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (mul_le_of_le_one_right
    ((m.mask i).starts.spread_nonneg (m.side i)) ((F.slot _).rk_le_one _)))

theorem bill_proj_le (w : (F.slot X).Cut A) :
    (∑ i, (F.fee (Y i)).bill ((F.proj m i).cut w)) ≤
      (F.fee X).bill w + (X.overhead Y : EReal) := by
  refine le_trans ?_ (hf.sum_into_le_bill m hX hY w)
  apply Finset.sum_le_sum
  intro i _
  rw [hf.bill_into _ (m.side i) (hY i) hX]
  exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr
    (mul_nonneg ((m.mask i).starts.spread_nonneg (m.side i)) (rk_nonneg _)))

theorem bill_relabel_le {u : (F.slot X).Cut A} {v : (F.slot X).Cut B}
    (p : ι → Port A B)
    (he : ∀ i, (F.proj m i).cut v = (F.slot _).push (p i) ((F.proj m i).cut u)) :
    (F.fee X).bill v ≤ (F.fee X).bill u + (X.overhead Y : EReal) := by
  refine (hf.bill_le_sum_into m v).trans (le_trans ?_ (hf.sum_into_le_bill m hX hY u))
  simp only [he, hf.into_push, Fee.bill_push]
  exact le_rfl

variable {R b : ℝ}

omit hf m hX hY in
private theorem flat (h : -R ≤ b) (x : ℝ) :
    Accrues (volume.restrict (Set.Ioc (-R) b)) (fun _ => ↑x) ↑((b+R)*x : ℝ) := by
  simpa [Real.volume_real_Ioc, max_eq_left (show 0 ≤ b+R by linarith)] using
    Accrues.const (volume.restrict (Set.Ioc (-R) b)) x

theorem toll_le_proj (h : -R ≤ b) {W : (F.slot X).Flag A} (hw : W.InRange (-R) b) :
    (F.fee X).toll R W ≤
      (∑ i, (F.fee (Y i)).toll R ((F.proj m i).flag W)) +
        ↑((b+R)*(X.mass * X.otherMass) : ℝ) := by
  refine ((F.fee X).toll_accrues hw).mono
    ((Accrues.finsetSum _ (fun i _ => (F.fee _).toll_accrues
      ((F.proj m i).flag_inRange hw))).add (flat h _)) ?_
  intro t
  simp only [Beam.ge_flag]
  apply hf.bill_le_proj m hX hY

theorem toll_proj_le (h : -R ≤ b) {W : (F.slot X).Flag A} (hw : W.InRange (-R) b) :
    (∑ i, (F.fee (Y i)).toll R ((F.proj m i).flag W)) ≤
      (F.fee X).toll R W + ↑((b+R)*X.overhead Y : ℝ) := by
  refine (Accrues.finsetSum _ (fun i _ => (F.fee _).toll_accrues
      ((F.proj m i).flag_inRange hw))).mono
    (((F.fee X).toll_accrues hw).add (flat h _)) ?_
  intro t
  simp only [Beam.ge_flag]
  apply hf.bill_proj_le m hX hY

theorem toll_relabel_le (h : -R ≤ b) {U : (F.slot X).Flag A} {V : (F.slot X).Flag B}
    (hu : U.InRange (-R) b) (hv : V.InRange (-R) b)
    (p : ι → Port A B)
    (he : ∀ i, (F.proj m i).flag V = (F.slot _).run (p i) ((F.proj m i).flag U)) :
    (F.fee X).toll R V ≤ (F.fee X).toll R U + ↑((b+R)*X.overhead Y : ℝ) := by
  refine ((F.fee X).toll_accrues hv).mono (((F.fee X).toll_accrues hu).add (flat h _)) ?_
  intro t
  apply hf.bill_relabel_le m hX hY p
  intro i
  rw [← Beam.ge_flag, he, Rack.ge_run, Beam.ge_flag]

end Surface.SlotLaw
end OAI.NumberTheory.Langlands.GaloisReciprocity
