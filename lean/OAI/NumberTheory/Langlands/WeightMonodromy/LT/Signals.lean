module

public import OAI.NumberTheory.Langlands.Indep
public import OAI.NumberTheory.Langlands.Traffic
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Masked signals

`ι` free masks (independent and uniform in the additive group `H`).
One dial per mask, transmitting its sum with some datum. Add a last dial,
transmitting a *different* datum plus the sum of masks. If the checksum
discrepancy (late dial minus sum of the others) is uniform, then jointly
all dials are uniform. Their joint reading has significant pairing with
any datum revealing that discrepancy.

Also: low-cost change estimates on individual dials in sparse books.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open Set Real

structure Signals (ι H Y : Type) [Fintype ι] [AddCommGroup H] where
  dial : Option ι → Y → H
  ripple : Y → H
  late (y) : dial none y = (∑ i, dial (some i) y) + ripple y
  equip : Equip ripple

namespace Signals

open Combinatorics.Langlands

variable {ι H Y : Type} [Fintype ι] [AddCommGroup H]
  (S : Signals ι H Y)

local notation "Ω" => Y × (ι → H)

def mask (i : Option ι) (m : ι → H) : H :=
  match i with
  | some j => m j
  | none => ∑ j, m j

def out (ω : Ω) (i : Option ι) : H := S.dial i ω.1 + mask i ω.2

def early (ω : Ω) (i : ι) : H := S.out ω (some i)

theorem late_out (ω : Ω) :
    S.out ω none = (∑ i, S.early ω i) + S.ripple ω.1 := by
  simp only [early,out,mask,S.late,Finset.sum_add_distrib]
  abel

theorem equip_y : Equip (fun ω => (ω.1, S.early ω)) := by
  let e : Ω ≃ Ω := {
    toFun := fun ω => (ω.1, S.early ω)
    invFun := fun v => (v.1, fun i => -S.dial (some i) v.1 + v.2 i)
    left_inv := fun ω => Prod.ext rfl (funext fun i => neg_add_cancel_left ..)
    right_inv := fun v => Prod.ext rfl (funext fun i => add_neg_cancel_left ..)
  }
  exact Equip.equiv e

theorem equip_rip : Equip (fun ω => (S.ripple ω.1, S.early ω)) :=
  (S.equip.prodMap Equip.id).comp S.equip_y

theorem equip_out : Equip S.out := by
  let v (h : H × (ι → H)) : Option ι → H
    | none => (∑ i, h.2 i) + h.1
    | some i => h.2 i
  let e : H × (ι → H) ≃ (Option ι → H) := {
    toFun := v
    invFun := fun a => (a none - ∑ i, a (some i), fun i => a (some i))
    left_inv := fun h => Prod.ext (add_sub_cancel_left ..) rfl
    right_inv := fun a => funext (by intro i; cases i; exact add_sub_cancel ..; rfl)
  }
  have eq : S.out = e ∘ (fun ω => (S.ripple ω.1, S.early ω)) := by
    funext ω i
    cases i
    · exact S.late_out _
    · rfl
  rw [eq]
  exact (Equip.equiv e).comp S.equip_rip

variable [Finite H]


theorem equip_one (i : Option ι) : Equip (fun ω => S.out ω i) := by
  have h : Equip (fun a : Option ι → H => a i) :=
    .of_translation (fun b => ⟨fun _ => b, fun _ => rfl⟩)
  exact h.comp S.equip_out

theorem equip_selection (s : Finset (Option ι)) :
    Equip (fun ω (i : s) => S.out ω i) := by
  classical
  have h : Equip (fun (a : Option ι → H) (i : s) => a i) := by
    refine .of_translation (fun b =>
      ⟨fun i => if hi : i ∈ s then b ⟨i,hi⟩ else 0, fun a => ?_⟩)
    funext i
    simp [i.property]
  exact h.comp S.equip_out

def channel (i : Option ι) : Reading Ω := (S.equip_one i).read

def band (s : Finset (Option ι)) : Reading Ω := (S.equip_selection s).read

variable [Nonempty Y]

theorem channel_mass (i) : (S.channel i).part.mass = log (Nat.card H) := by
  rw [Partn.mass, Partn.count_eq _ (S.equip_one i).surjective]
  rfl

theorem band_mass (s) : (S.band s).part.mass = s.card * log (Nat.card H) := by
  rw [Partn.mass, Partn.count_eq _ (S.equip_selection s).surjective]
  · rw [Nat.card_fun, Nat.card_eq_fintype_card (α := {x // x ∈ s}),
      Fintype.card_coe,Nat.cast_pow,log_pow]
  · rfl

variable [Finite Y]

theorem channel_indep {s : Finset (Option ι)} {i} (hi : i ∉ s) :
    (S.channel i).Indep (S.band s) := by
  classical
  have h : Equip (fun a : Option ι → H => (a i, fun j : s => a j)) := by
    refine .of_translation (fun b =>
      ⟨fun j => if hj : j ∈ s then b.2 ⟨j,hj⟩ else b.1, fun a => ?_⟩)
    ext
    · simp [hi]
    · simp
  exact .of_equip (h.comp S.equip_out) le_rfl le_rfl

theorem band_insert [DecidableEq (Option ι)] {s} {i} (hi : i ∉ s) :
    S.band (insert i s) = (S.channel_indep hi).joint := by
  apply Reading.ext
  rw [Reading.Indep.joint_part]
  ext x y
  simp [channel,band,Equip.read_same,funext_iff]

private theorem assemble :
    S.band Finset.univ = (Reading.Indep.of_equip (r := S.equip_rip.left.read)
      (s := S.equip_rip.right.read) S.equip_rip le_rfl le_rfl).joint := by
  apply Reading.ext
  rw [Reading.Indep.joint_part]
  ext x y
  simp only [band, Equip.read_same, Partn.same_sup]
  constructor
  · intro h
    have a (i) := congrFun h ⟨i,Finset.mem_univ _⟩
    have e : S.early x = S.early y := funext fun _ => a _
    have n : S.out x none = S.out y none := a _
    rw [S.late_out, S.late_out,e] at n
    exact ⟨add_left_cancel n,e⟩
  · rintro ⟨e,h⟩
    funext ⟨i,_⟩
    cases i with
    | some i => exact congrFun h i
    | none => dsimp; rw [S.late_out,S.late_out,h,e]

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book (Y × (ι → H)) X)

theorem pairing_univ (R : Reading Y)
    (hp : ∀ x y, R.part.same x y → S.ripple x = S.ripple y) :
    B.rate * log (Nat.card H) ≤
      pairing (B (S.band Finset.univ).point) (B.left R.point) := by
  let L := S.equip_rip.left.read
  have hl : L ≤ R.prod ⊥ :=
    Partn.le_def.mpr (fun _ _ h => hp _ _ h.1)
  have hm : L.part.mass = log (Nat.card H) := by
    rw [Partn.mass, Partn.count_eq _ S.equip_rip.left.surjective]
    rfl
  have u : B.left R.point = B (R.prod ⊥).point := by
    rw [Reading.point_prod, Reading.point_bot]; rfl
  have v : S.equip_rip.right.read.Indep (R.prod ⊥) :=
    (.of_equip S.equip_y.swap le_rfl
      (Partn.le_def.mpr (by
        intro x y h
        change x.1 = y.1 at h
        simp [h])))
  rw [u, S.assemble, ← B.add_joint]
  refine le_trans ?_ (pairing_coneAdd_ge ..)
  rw [B.pairing_indep v, add_zero,B.pairing_of_le hl,hm]

private theorem traffic_of_decode
    (R T : Reading Ω) (e : Ω → H)
    (h : ∀ x y, e x = e y → R.part.same x y → T.part.same x y) :
    R.traffic T ≤ logSize (range e) := by
  refine (R.traffic_le_iff T).mpr (fun x => ?_)
  have choose_y (a : T.part.Label) :
      ∃ y : Ω, a ∈ R.meets T x → R.part.same x y ∧ T.part.label y = a := by
    by_cases ha : a ∈ R.meets T x
    · obtain ⟨y,hy,rfl⟩ := ha
      exact ⟨y, fun _ => ⟨hy,rfl⟩⟩
    · exact ⟨x, fun hx => (ha hx).elim⟩
  choose y hy using choose_y
  refine logSize_le_of_injOn (fun a => e (y a)) (fun _ _ => ⟨_,rfl⟩) ?_
  intro a ha b hb eq
  rw [← (hy a ha).2, ← (hy b hb).2, Partn.label_eq]
  exact h _ _ eq ((hy a ha).1.symm.trans (hy b hb).1)

variable [Nonempty ι]

omit [Nonempty Y] in
private theorem equip_alt (i : Option ι) (g : Y → H) :
    Equip (fun ω : Ω => g ω.1 + mask i ω.2) := by
  classical
  have e (z : H) : ∃ n, ∀ m : ι → H, mask i (m+n) = mask i m + z := by
    cases i
    · exact ⟨Pi.single (Classical.arbitrary ι) z, fun m => by
        simp [mask,Finset.sum_add_distrib]⟩
    · exact ⟨fun _ => z, fun _ => rfl⟩
  refine .of_equiv (fun z w => ?_)
  obtain ⟨n,hn⟩ := e (w-z)
  refine ⟨(Equiv.refl Y).prodCongr (Equiv.addRight n), fun ω => ?_⟩
  change _ ↔ g ω.1 + mask i (ω.2+n) = w
  rw [hn, ← add_assoc, add_sub, sub_eq_iff_eq_add, add_comm w z, add_left_inj]

/-- Repair cost vs. a negative reading, by replacing just the unmasked dial. -/
theorem pairing_repair (sp : B.Sparse) (i : Option ι) (R : Reading Y)
    (g : Y → H) (hg : ∀ x y, R.part.same x y → g x = g y)
    {cost : ℝ} (he : logSize (range fun y => g y - S.dial i y) ≤ cost) :
    |pairing (B (S.channel i).point) (B.left R.negPoint)| ≤
      B.rate * √(200 * (1 + 2*cost) * R.negPoint.energy) := by
  let P := S.channel i
  let Q := (equip_alt i g).read
  have hQ : Q ≤ R.prod ⊤ := by
    refine Partn.le_def.mpr (fun x y h => ?_)
    have hm : x.2 = y.2 := h.2
    exact congrArg₂ _ (hg _ _ h.1) (congrArg (mask i) hm)
  have neutral : pairing (B Q.point) (B.left R.negPoint) = 0 := by
    rw [pairing_comm]
    simpa only [Reading.negPoint_prod,Reading.negPoint_top,Book.left_apply] using B.pairing_neg_of_le hQ
  let e (ω : Ω) := g ω.1 - S.dial i ω.1
  have iff (x y : Ω) (heq : e x = e y) :
      P.part.same x y ↔ Q.part.same x y := by
    change S.dial i x.1 + mask i x.2 = S.dial i y.1 + mask i y.2 ↔
      g x.1 + mask i x.2 = g y.1 + mask i y.2
    unfold e at heq
    rw [add_comm (S.dial i y.1), ← sub_eq_sub_iff_add_eq_add,
      add_comm (g y.1), ← sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_sub_eq_sub.mp heq]
  have cost' : logSize (range e) ≤ cost := by
    refine (logSize_mono ?_).trans he
    rintro _ ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  have toll : P.toll Q ≤ 2 * cost := by
    rw [Reading.toll,two_mul]
    exact add_le_add
      ((traffic_of_decode P Q e (fun x y h => (iff x y h).mp)).trans cost')
      ((traffic_of_decode Q P e (fun x y h => (iff x y h).mpr)).trans cost')
  have := B.rate_nonneg
  rw [← sub_zero (pairing ..), ← neutral]
  refine (abs_pairing_sub_le ..).trans ?_
  rw [← sqrt_sq B.rate_nonneg, ← sqrt_mul (by positivity)]
  apply le_sqrt_of_sq_le
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right
    ((sp P Q).trans (mul_le_mul_of_nonneg_left (add_le_add_right toll _) (by positivity)))
    (sq_nonneg _)).trans ?_
  rw [B.left.dist_zero_sq, Book.rate_left]
  ring_nf
  exact le_rfl

end Signals
end OAI.NumberTheory.Langlands.WeightMonodromy.LT
