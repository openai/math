module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.RailLaw.Rail
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.Fr.Present
import OAI.NumberTheory.Langlands.Fr.Height

/-!
# A one-hot column bill test

Join formed by paying for just one row (after a unit shear).
If the through-columns of that join are presented by a trajectory Z,
we can use its rail to compute the bill.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

namespace Join

open Rates Real Matrix Digit Fr Period MeasureTheory

variable {p : Nat.Primes} {ρ ι : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype ι] [DecidableEq ι]

local notation "Lat" => Submodule (AinfC p) (ι → FrameC p)

/-- External inputs: the column lattice of an upper frame, lowered
by a rational bracket; and a rail realizing the through-columns
of a lower frame. -/
structure Support (p : Nat.Primes) : Prop where
  layer {ι : Type} [Fintype ι] [DecidableEq ι] (y : Fr p ι) {q : ℚ} (hq : 0 ≤ q) :
    sink q (cols y.val).range = (cols y.val).range ⊓ deep p ι (q * logP p)
  lift {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℝ} {x y : Fr p ι}
    (h : SubAt d x y) (hd : 0 < d) :
    ∃ L, L ⊔ deep p ι d = span d x ∧
      Rail (cols y.val).range L ((deg x : ℝ) - deg y)

private lemma feeds_le {X Y : Sheet p ι} (h : X.Feeds Y 1) : X.U ≤ Y.U := by
  have hlat : lat X.g ≤ lat Y.g := fun _ hx => by simpa using h.g _ hx
  rw [Sheet.U, Sheet.U, ← ker_image _ _ hlat]
  rintro _ ⟨x,-,rfl⟩; exact ⟨x,rfl⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma shear
    {a b : ρ} (ne : a ≠ b) (X F : ρ → Lat) (h : X a ≤ F a) :
    (columns X).map (rows (AinfC p) (transvection b a (1 : ℚ))) ⊔ columns F =
      columns (fun i => if i = b then X b ⊔ X a else X i) ⊔ columns F := by
  refine le_antisymm (sup_le (le_trans ?_ le_sup_left) le_sup_right) (sup_le ?_ le_sup_right)
  · rintro _ ⟨x,hx,rfl⟩ i -
    rw [rows_transvection, Pi.add_apply, one_smul]
    dsimp only
    split
    · subst i
      rw [Pi.single_eq_same]
      exact add_mem (Submodule.mem_sup_left (hx b trivial)) (Submodule.mem_sup_right (hx a trivial))
    · rw [Pi.single_eq_of_ne (by assumption), add_zero]; exact hx i trivial
  · intro x hx
    have hb := hx b trivial
    simp only [↓reduceIte] at hb
    obtain ⟨z,hz,y,hy,e⟩ := Submodule.mem_sup.mp hb
    have ho (i) (hi : i ≠ b) : x i ∈ X i := by simpa [hi] using hx i trivial
    let w := Function.update (Function.update x a y) b z
    refine Submodule.mem_sup.mpr ⟨_, ⟨w,?_,rfl⟩, _, ?_, add_sub_cancel ..⟩
    · intro i _
      simp only [w, Function.update_apply]
      split_ifs
      · subst i; exact hz
      · subst i; exact hy
      · exact ho i ‹_›
    rw [rows_transvection, one_smul]
    intro i _
    obtain rfl | hi := eq_or_ne i b
    · simp [w,ne,e]
    obtain rfl | ha := eq_or_ne i a
    · simpa [w,hi] using h (sub_mem (ho i hi) hy)
    · simp [w,hi,ha]

/-- Through a scale, the joined columns agree with a frame. Thus
at every rational bracket strictly before the scale they agree
with a *rail*. -/
private lemma switches (hc : Support p) {D s : ℝ} (hs : 0 < s) (hd : 0 < D)
    {x y : Fr p ι} {M : Lat}
    (le : M ≤ (cols y.val).range)
    (eq : M ⊔ deep p ι (D/s) = span (D/s) x) :
    ∃ L, Rail (cols y.val).range L ((deg x : ℝ) - deg y) ∧
      Tile.Weakens s (cols y.val).range ⟨0,M,D⟩ ⟨0,L,D⟩ := by
  have h : SubAt (D/s) x y := span_le.mp (eq.ge.trans (sup_le_sup le le_rfl))
  obtain ⟨L,eq',rail⟩ := hc.lift h (div_pos hd hs)
  refine ⟨L,rail,rfl,le_rfl,?_⟩
  intro q hq hw
  have w : q * logP p ≤ D / s := by
    obtain rfl | hw := hw
    · simpa using (div_pos hd hs).le
    exact (le_div_iff₀' hs).mpr hw.le
  let Q := deep p ι (q * logP p)
  have qeq : M ⊔ Q = L ⊔ Q := by
    dsimp only [Q]
    rw [← sup_eq_right.mpr (deep_anti w : _ ≤ Q), ← sup_assoc, eq, ← eq', sup_assoc]
  rw [hc.layer y hq]
  dsimp only
  rw [sup_comm, inf_sup_assoc_of_le _ le, sup_comm L, inf_sup_assoc_of_le _ rail.le,
    sup_comm _ M, qeq, sup_comm L]

variable [PlayAPI]

omit [Fintype ι] [DecidableEq ι] in
private lemma hot {U M : ρ → Lat} (le : ∀ i, M i ≤ U i) {b : ρ} {s D : ℝ} (hs : 0 < s)
    {L r} (rail : Rail (U b) L r) (sw : Tile.Weakens s (U b) ⟨0,M b,D⟩ ⟨0,L,D⟩)
    {h} (hh : 0 ≤ h) (lt : h < D) :
    columnFee s U (columns M) (fun i => if i = b then h else 0) = h * r := by
  let x : ρ → Tile p (ι → FrameC p) := fun i => ⟨0,M i,D⟩
  let y := Function.update x b ⟨0,L,D⟩
  let z := Function.update x b ⟨h,L,0⟩
  have P : Play s U x y 1 0 := by
    refine .weaken fun i => ?_
    unfold y
    obtain rfl | hi := eq_or_ne i b
    · rw [Function.update_self]
      exact sw
    rw [Function.update_of_ne hi]
    exact .refl ..
  have Q : Play s U y z 1 (h * r) := by
    refine .heat b ?_ fun i hi => by simp [y,z,hi]
    simp only [y,z,Function.update_self]
    exact ⟨(zero_add _).symm, rfl, hh, rail, (add_zero _).le.trans lt.le, lt⟩
  rw [show (fun i => if i = b then h else 0) = fun i => (z i).t by
    ext i; by_cases hi : i = b <;> simp [z,x,hi]]
  simpa using PlayAPI.fee (P.trans Q) hs (fun _ => rfl) le

lemma prove (hc : ∀ p, Support p) : RailLaw := by
  intro p ρ ι _ _ _ _ v s D T hv a b ne feeds Z W hz _ spanEq h hh lt
  rw [height,height, ← integral_sub (integrable_deg hz.sane.step)
    (integrable_deg (hv b).sane.step), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  let M := fun i => if i = b then (v b).col u ⊔ (v a).col u else (v i).col u
  have le (i) : M i ≤ (v i).U := by
    unfold M
    split
    · subst i
      exact sup_le ((hv b).col_le u hu) (((hv a).col_le u hu).trans (feeds_le feeds))
    · exact (hv i).col_le u hu

  have eq : M b ⊔ deep p ι (D / exp u) = span (D / exp u) (Z.T.M u) := by
    have z := spanEq u hu
    dsimp only at z
    unfold M
    rw [ite_eq_left rfl, div_eq_mul_inv, ← exp_neg, ← z, ← (hv b).lift u hu, ← (hv a).lift u hu,
      sup_sup_sup_comm, sup_idem]

  obtain ⟨_,rail,sw⟩ := switches (hc p) (exp_pos _) (hh.trans_lt lt) (le b) eq
  have bill := hot le (exp_pos _) (b := b) rail sw hh lt

  rw [Sheet.part, Finset.sum_eq_single b _ (by simp), ite_eq_left rfl]
  · rw [columnFee, shear ne]
    · unfold columnFee M at bill
      rw [bill, Sheet.index, ← mul_sub, sub_sub_sub_cancel_right]
    · rw [ite_eq_right ne, zero_div]
      refine le_iSup₂_of_le (0:ℚ) (by simp) ?_
      simpa [sink] using (hv a).col_le u hu
  · intro i _ hi
    rw [ite_eq_right hi, zero_mul]

end Join

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
