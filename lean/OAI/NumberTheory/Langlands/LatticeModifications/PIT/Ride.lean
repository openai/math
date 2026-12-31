module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks.Bill.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spinner
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Porch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spat

/-! Propagation of absolute comparisons through a fee insertion. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac Topology
open Filter Supply ArithmeticShtukas.Sparks

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {m : I → Marker}

section Year
variable {B : Bench} (q : Lamp B) {X Y : q.C}

lemma gap_push_expense (f : Mor X Y) (u v : Sb X) :
    q.gap u v ≤ q.gap (f.push u) (f.push v) + q.ν f.ker.obj := by
  rw [q.gap_gc, Mor.pull_push]
  refine (q.gap_triangle ..).trans (add_le_add le_rfl ?_)
  rw [sup_comm, q.gap_sup_base]
  rw [q.gap_right]
  exact q.ν_epic (Sb.proj_epic _)

lemma gap_minute (u v : Sb X) : q.gap u v ≤ q.factor * gap u v := by
  rw [gap_eq_bill]
  exact q.film.ν_le_value _

lemma gap_extend (u v : Sb X) (n) (h : q.film.foot X n ≤ v) :
    q.factor * gap u v ≤ n * q.gap u v := by
  rw [gap_eq_bill]
  exact q.film.value_le n (q.film.void_defect _ _ n h)
end Year

def tariff (s : Station I) (p : Lamps M) (m : I → Marker) : Bill s.U where
  factor i := (p i).factor
  unit := s.unit m
  pos i := (p i).pos
  works i := (s.s i).unit_pos _

variable {X Y : ∀ i, (p i).C}

def Booted (s : Station I) (p : Lamps M) (m : I → Marker) {X : ∀ i, (p i).C}
    (u : ∀ i, Sb (X i)) :=
  ∃ n, (tariff s p m).Fits (fun i => (p i).film.foot (X i) n) u

variable {u v : ∀ i, Sb (X i)} {w t : ∀ i, Sb (Y i)}

lemma Ble.minute (h : (tariff s p m).Fits u v) : Ble s p m u v :=
  Ble.tiny_of (h.cost.tendsto fun _ => gap_nonneg ..) (.of_forall fun i =>
    div_le_div_of_nonneg_right (gap_minute ..) ((s.s i).unit_pos _).le)

lemma Ble.inflate (h : Ble s p m u v) (r : Booted s p m v) :
    (tariff s p m).Fits u v := by
  obtain ⟨n,r⟩ := r
  refine Bill.Fits.trans ?_ (r.join ((tariff s p m).small _))
  have a := (tendsto_const_nhds (x := (n:ℝ))).mul h
  rw [mul_zero] at a
  intro ε pos
  filter_upwards [a.eventually (ge_mem_nhds pos)] with i k
  rw [← mul_div_assoc] at k
  refine le_trans (div_le_div_of_nonneg_right ?_ ((s.s i).unit_pos _).le) k
  exact (gap_extend _ _ _ _ le_sup_left).trans
    (mul_le_mul_of_nonneg_left ((p i).gap_anti _ le_sup_right) (Nat.cast_nonneg _))

lemma Ble.inside (f : ∀ i, Mor (X i) (Y i))
    (k : Small s p m (fun i => (f i).ker.obj))
    (h : Ble s p m (fun i => (f i).push (u i)) (fun i => (f i).push (v i))) :
    Ble s p m u v := by
  have a := Tendsto.add h k
  rw [zero_add] at a
  apply Ble.tiny_of a
  refine .of_forall fun i => ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (gap_push_expense ..) ((s.s i).unit_pos _).le

lemma Booted.mono (h : Booted s p m u) (f : (tariff s p m).Fits u v) : Booted s p m v :=
  let ⟨n,r⟩ := h
  ⟨n,r.trans f⟩

lemma Spin.Shifts.slide
    {f : ∀ i, Mor (X i) (Y i)} (h : Spin.Shifts s p m f u w)
    (sends : Ble s p m (fun i => (f i).push (v i)) t)
    (r : Booted s p m u) (q : Booted s p m t) :
    ((tariff s p m).Fits u v → (tariff s p m).Fits w t) ∧
    ((tariff s p m).Fits t w → (tariff s p m).Fits v u) :=
  ⟨fun a => (h.fills.routed (((Ble.minute a).along_push f).routed sends)).inflate q,
   fun a => (Ble.inside f h.clear.1 (sends.routed ((Ble.minute a).routed h.fills))).inflate r⟩

section
variable {R E : Battery M}

def CoinSized (s : Station I) (E : Battery M) := ∀ᶠ i in s.U.f, (M.bench i).rank (E i) = 1

lemma CoinSized.fits (r : CoinSized s E) : Spin.FitsBattery s E :=
  ⟨1,r.mono fun _ h => h.le⟩

lemma boots_iff (h : ∀ i, (p i).Full) (r : CoinSized s E)
    (u v : ∀ i, (p i).Cut (R i)) :
    (tariff s p m).Fits (fun i => (p i).wr (u i) (E i)) (fun i => (p i).wr (v i) (E i)) ↔
    (tariff s p m).Fits u v := by
  have e : ∀ᶠ i in s.U.f, gap ((p i).wr (u i) (E i)) ((p i).wr (v i) (E i)) = gap (u i) (v i) :=
    r.mono fun i e => by rw [gap_eq_bill,gap_eq_bill,(h i).len_defect_wr,e,mul_one]
  exact ⟨fun a => a.cost.mono (e.mono fun _ h => h.ge),fun a => a.cost.mono (e.mono fun _ h => h.le)⟩

lemma Booted.wr (h : ∀ i, (p i).Full) (r : CoinSized s E)
    {u : ∀ i, (p i).Cut (R i)} (b : Booted s p m u) :
    Booted s p m (fun i => (p i).wr (u i) (E i)) := by
  obtain ⟨n,g⟩ := b
  refine ⟨n,?_⟩
  rw [← boots_iff h r] at g
  exact g.left fun i => ((h i).foot_wr _ _ n).ge
end
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
