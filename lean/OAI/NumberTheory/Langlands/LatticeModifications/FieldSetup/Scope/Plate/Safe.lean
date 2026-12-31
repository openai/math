module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Range
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Purity
import OAI.NumberTheory.Langlands.Harness
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Rebase
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Frost

import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cog

/-! # Uniform trajectory guard -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate

open Fr Matrix Coil Digit

variable {p : Nat.Primes} {r n m : ℕ} {t : ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "π" => Tag.z (pTag p)
local notation "sc" => GeneralLinearGroup.scalar

lemma whole (t) (r : ℕ) : IsInt t (π ^ r).val := by
  rw [Units.val_pow_eq_pow_val,pTag_val]
  exact (isInt_natCast _).pow _

lemma whole_int (t) {k : ℤ} (h : 0 ≤ k) : IsInt t (π ^ k).val := by
  simpa [← zpow_natCast,Int.toNat_of_nonneg h] using whole (p := p) t k.toNat

lemma duo_scalar {a} {k : ℤ} (h : near t a (π ^ k)) (hk : |k| ≤ r) :
    Duo t (π ^ r) 1 (sc ι a) := by
  rw [abs_le] at hk
  refine Duo.right ?_ (twin_scalar h).mate.symm
  constructor
  · have hh := (duo_self (whole_int t (k := r-k) (by omega)) (1 : Fr p ι)).1.left
      (sc _ (π ^ k))
    rwa [← mul_assoc,← map_mul, ← zpow_add,add_sub_cancel, zpow_natCast, mul_one (sc _ (π ^ k))] at hh
  · rw [← map_mul, ← zpow_natCast, ← zpow_add]
    simpa using (duo_self (whole_int t (k := r+k) (by omega)) (1 : Fr p ι)).1


local notation "D" r:arg t:arg => (Real.exp (-(r : ℝ)) * t)

lemma duo_after {v} (ht : 0 < t) (hv : -(r : ℝ) ≤ v)
    {x : Fr p ι} (hx : Duo t (π ^ m) x 1) (u : ℝ) :
    Duo (D r t * Real.exp (-u)) (π ^ m) (twist p (after p v u) x) 1 := by
  have hh := duo_twist hx (after p v u)
  rw [map_pow,ft_pTag,map_one] at hh
  refine hh.mono ?_
  rw [mul_right_comm _ t, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr (by linarith : -(r:ℝ) + -u ≤ v-u)).trans (exp_after v u)) ht.le

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a : S.QuakeShape} {s : Bool} {X : l.Plate a s} {d : S.Dial}

public structure Safe (X : l.Plate a s) (n : ℕ) (t : ℝ) : Prop where
  real : X.Realized
  pos : 0 < t
  le : t ≤ logP p
  shallow : X.Shallow t
  clear : X.Clear n t

namespace Safe

variable (hx : X.Safe n t) (hr : Range p d r)

include hx


local notation "N" => Fintype.card S.Leg

lemma vertex (i e) :
    Duo t (π ^ (n + N)) (X.vertex i e) 1 := by
  have hh : X.Clear n (t / (p:ℝ)) := hx.clear.mono_depth
    (div_le_self hx.pos.le (by exact_mod_cast p.prop.one_lt.le))
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  simpa [hp] using hx.real.close_out hx.shallow Nat.zero_lt_one (by simp [hp]) hh i e

lemma panel (i) :
    Duo t (π ^ 1) (X.aux i) 1 :=
  (hx.real.aux_duo i t).symm.more (cool (hx.shallow _) ((hx.real.shellac _).whole _)
    Nat.zero_lt_one (by simp))

include hr

lemma amp (b u) :
    Duo (D r t * Real.exp (-u)) (π ^ r) 1
      (sc (S.Idx b) (amplitude d X.z b u)) := by
  refine duo_scalar ?_ (hr.swing b u)
  rw [amplitude_eq,Dial.swing]
  apply near_prod_zpow
  intro i
  rw [zpow_mul',zpow_natCast,zpow_sub,Coil.single]
  have he : D r t * Real.exp (- -(r : ℝ)) = t := by
    rw [mul_right_comm _ t,← Real.exp_add]; simp
  have hp : 0 < D r t := mul_pos (Real.exp_pos _) hx.pos
  exact (near _).pow _ ((near _).div
    (load_pure (hr.time i) hp (by rw [he]; exact hx.shallow _) _)
    (load_pure (show -(r:ℝ) ≤ shutter from neg_le_neg (by exact_mod_cast hr.one)) hp (by
      rw [he]; exact mist_iff.mpr (near_mono (mist_iff.mp mist_beta) hx.le)) _))


lemma aux (i u) :
    Duo (D r t * Real.exp (-u)) (π ^ 1) (X.auxAt i (Cursor.aux p d i u)) 1 := by
  rw [auxAt]
  split
  · exact duo_after hx.pos (hr.hour (some i)) (by simpa using (hx.panel i).dual) u
  · exact duo_self (whole ..) _

variable [HaveBridge]

lemma main (u) :
    Duo (D r t * Real.exp (-u)) (π ^ (n + N))
      (X.mainAt (Cursor.main (a.arr s) p d u)) 1 := by
  have hc i j := duo_combine (l.integral_Bf _) (whole ..) (hx.vertex i) (hx.vertex j)
  have h i j : Duo t (π ^ (n + N)) (l.combine (X.vertex i,X.vertex j)) 1 := by
    rw [← map_one l.combine]
    exact hc i j
  exact duo_after hx.pos (hr.hour none) (h _ _) u

lemma duo (b u) (hm : n + (N + 1 + r) ≤ m) :
    Duo (D r t * Real.exp (-u)) (π ^ m) 1 (X.peel d b u) := by
  apply cold_mono (n := r + (n+N+1)) _ (by omega)
  rw [pow_add]
  refine (hx.amp hr b u).trans ?_
  cases b with
  | none =>
    simpa only [mul_one] using!
      (cold_mono (hx.main hr u).symm (Nat.le_succ _)).left
        (sc _ (amplitude d X.z none u))
  | some i =>
    simpa only [mul_one] using!
      (cold_mono (hx.aux hr i u).symm (by omega : 1 ≤ n+N+1)).left
        (sc _ (amplitude d X.z (some i) u))

public lemma bounds (b j) (hm : n + (N + 1 + r) ≤ m) :
    Bounds (X.rung b (-m)) (X.rung b m) (X.path d b j).M
      (D r t * Real.exp (-j)) := by
  have hh u :
      Duo (D r t * Real.exp (-j) * Real.exp (-u)) (π ^ m)
        (Fr.rat (X.ref b)) ((X.path d b j).M u) := by
    have h := (hx.duo hr b (u+j) hm).left (Fr.rat (X.ref b))
    rwa [mul_one, ← M_eq, neg_add_rev,Real.exp_add, ← mul_assoc] at h
  rw [rung,rung,zpow_neg,zpow_natCast]
  refine ⟨X.step_path ..,
    (Period.lat_uniform_pow _ _).trans (Period.le_lat_uniform_pow _ _),
    fun u _ => ?_,fun u _ => ?_⟩
  · dsimp only
    rw [map_mul,map_pow,rat_uniform,← map_pow]
    exact (hh u).1
  · dsimp only
    rw [map_mul,map_inv,map_pow,rat_uniform,← map_pow,← map_inv]
    exact (hh u).other

end Safe

open Filter _root_.Topology

public lemma exists_safe (hx : X.Realized) (hn : X.Thick n) : ∃ t, X.Safe n t := by
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), X.Shallow t := by
    obtain ⟨q,y,h⟩ := hx
    apply eventually_all.mpr
    intro i
    rw [h.z]
    obtain ⟨d,hd,h⟩ := mist_tag _
    exact (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hd)).mono fun _ ht =>
      mist_iff.mpr (near_mono (mist_iff.mp h) ht)
  apply Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
  filter_upwards [((thick_iff_eventually X _).mp hn),hs,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (logP_pos p))]
    with t hc h ht hle
  exact ⟨hx,ht,hle,h,hc⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate
