module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Cipher.Fold
public import OAI.NumberTheory.RankCircuits.Cipher.Tooth
public import OAI.NumberTheory.RankCircuits.Crystal.Shade
public import OAI.NumberTheory.RankCircuits.Crystal.Flyer
public import OAI.NumberTheory.EllipticRank.Oscillator.Splice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Cipher.Auger
open EC Crystal.Deck

section
variable (n : ℕ) [NeZero n]

def natMod : Fin n ≃ ZMod n where
  toFun x := x.val
  invFun x := ⟨x.val,x.val_lt⟩
  left_inv x := Fin.ext (by dsimp; rw [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt])
  right_inv x := ZMod.natCast_zmod_val x

def codec (k : ℕ) : (Fin k → ZMod n) ≃ ZMod (n^k) :=
  ((Equiv.piCongrRight (fun _ => (natMod n).symm)).trans finFunctionFinEquiv).trans (natMod _)

theorem codec_eq (k x) : codec n k x = ∑ j, (x j).val • ((n:ZMod (n^k)) ^ j.val) := by
  change ((finFunctionFinEquiv (fun j => (natMod n).symm (x j))).val : ZMod (n^k)) = _
  rw [finFunctionFinEquiv_apply]
  simp [natMod]
end

open Igneous

variable {E : Env} (u : Job E) {r : Rack}
abbrev Spoke := Bool × Fin u.k

def prong (j : Spoke u) : Grid u.d :=
  mold _ (Pi.single j.1 (E.ℓ ^ j.2.val))

def screw : (Spoke u → ZMod E.ℓ) ≃ Grid u.d :=
  ((Equiv.curry ..).trans (Equiv.piCongrRight (fun _ => codec E.ℓ u.k))).trans (mold u.d).toEquiv

theorem prong_sum (x : Spoke u → ZMod E.ℓ) :
    ∑ j, (x j).val • prong u j = screw u x := by
  simp only [prong,← map_nsmul,← map_sum]
  change _ = mold u.d (fun b => codec E.ℓ u.k (fun j => x (b,j)))
  apply congrArg
  funext b
  rw [codec_eq,Fintype.sum_prod_type,Finset.sum_apply,Fintype.sum_eq_single b]
  · rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_eq_same]
    rfl
  · intro c h
    simp [h.symm]

abbrev Tooth := Fin 2 × Spoke u

theorem card_tooth : Nat.card (Tooth u) = u.k * 4 := by
  simp [Tooth,Spoke]
  omega

variable (a : StdDuet r)

include a in
theorem step_dvd : r.step u ^ 12 ∣ u.d := by
  rw [Rack.step,← pow_mul,mul_comm]
  have : 1 ≤ r.levels := Fin.pos a.1
  exact pow_dvd_pow _ ((Nat.mul_le_mul_right _ (by omega)).trans (r.stride_le u))

include a in
theorem has_code : ∃ c : (Tooth u → ZMod E.ℓ) → Wire.Header r u, Cover c := by
  apply Cover.exists_of_dvd
  rw [Nat.card_fun,card_tooth,pow_mul]
  simp [Wire.Header,Header]
  exact (step_dvd u a).trans (dvd_pow_self _ (by decide))

variable (room : u.k * 4 ≤ r.batch) (s : r.BitSlot)

def inject (room : u.k * 4 ≤ r.batch) : Tooth u ↪ Fin r.batch :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rwa [← Nat.card_eq_fintype_card,card_tooth,Fintype.card_fin]))

def pattern (room : u.k * 4 ≤ r.batch) (s : r.BitSlot) :
    r.Pattern u (Wire.Header r u) (Tooth u) where
  bit := ⟨fun p => (s,p.1,inject u room p.2,false),by rintro ⟨_,_⟩ ⟨_,_⟩; simp⟩
  code := (has_code u a).choose
  mark j k := if k = a.slot j.1 then prong u j.2 else 0

local notation "P" => pattern u a room s

def select : r.Letters u →+ Wire.Note u a where
  toFun y i := y (a.slot i)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem swing_cover : Cover (fun x => select u a ((P).swing x)) := by
  have h := Cover.pi ((Cover.equiv (screw u)).comp
    (Cover.surj_add _ (Rack.Mill.chop_onto u a.1))) (I:=Fin 2)
  convert (Cover.equiv (Equiv.curry ..)).comp h using 1
  funext x i
  change (P).swing x (a.slot i) = _
  rw [Rack.Pattern.swing_row,Fintype.sum_prod_type,Fintype.sum_eq_single i]
  · rw [← prong_sum]
    simp only [pattern,↓reduceIte]
    rfl
  · intro j ne
    simp [pattern,a.inj.ne (Ne.symm ne)]

def pane := (P).strip (r.step u ^ 12)
local notation "S" => pane u a room s

theorem ready : (S).Ready := (P).ready (has_code u a).choose_spec (step_dvd u a)

theorem hide {b} (k : (S).hide b) : b.1 = s := by obtain ⟨j,rfl⟩ := k; rfl

theorem locate {i p} (h : (S).shift i p ≠ 0) : ∃ j, p.1 = a.slot j := by
  obtain ⟨j,_,z⟩ := (P).locate h
  exact ⟨_,by_contradiction (fun h' => z (ite_eq_right h'))⟩

theorem reads {g} (t : Wire.Shades a g) :
    ∃ x d, (S).Reads x d ∧ Rack.Leash g Wire.pilot x := by
  classical
  obtain ⟨q,mild,swap,e⟩ := t
  have z : Cover q := by
    apply Cover.of_transitive
    intro y z
    obtain ⟨f,h⟩ := swap (Equiv.swap y z)
    refine ⟨f,fun p => ?_⟩
    rw [← (Equiv.swap y z).injective.eq_iff,h, Equiv.swap_apply_left]
  obtain ⟨d,hd⟩ := (P).reads (has_code u a).choose_spec (r.step u ^ 12)
    (fun y => q (select u a y))
    (fun y => by
      simp only [map_sub]
      exact ((swing_cover ..).comp (Cover.equiv (Equiv.subLeft _))).comp z)
    (fun _ _ => by rw [map_add,map_nsmul,mild])
  exact ⟨_,_,hd,e⟩

end Cipher.Auger

namespace Cipher

open Crystal.Deck NSA Growth ScaleSeq Igneous Square Harp Leaf Hearth Ramp Tunnel Arena.Pt
open scoped Rack

namespace Strip
variable {E : EC.Env} {B : Obj.{0}} (S : Strip E B)

@[internal] def Reels (x : Packet E ⟶ᵢ B) (p : HPerm (Cell E)) (d : HPerm (Packet E)) : Prop :=
  ★(∃ y, S.Reads y d ∧ Rack.Leash p x y)

@[internal] def CanRead (x : Packet E ⟶ᵢ B) (p : HPerm (Cell E)) : Prop :=
  ∃ d, S.Reels x p d

end Strip

namespace Jamb
section
variable (E : EC.Env) (a : Duet)

theorem room : depthN E * 4 ≤ batchCount := by
  have h : (depthN E : ℝˢ) * 4 ≤ batchCount := by trop
  standardize with h; exact_mod_cast h

@[internal] def ice : BitSlot := ★[h:=slotCount_pos](⟨0,h⟩)

theorem ice_zero : temp (tau ice) = 0 := temp_zero (by standardize; simp)

@[internal] def glass : Strip E (Panel E) :=
  ★[u:=job E,h:=room E,s:=ice](Auger.pane u a h s)

local instance panelNonempty : Nonempty (Panel E) := by standardize; infer_instance

theorem glass_ready : (glass E a).Ready := by standardize; exact Auger.ready ..

theorem glass_reads {g} (h : Shades a g) :
    (glass E a).CanRead (pilot E) g := by
  standardize with h
  obtain ⟨x,d,w,e⟩ := Auger.reads _ _ _ _ h
  exact ⟨d,x,w,e⟩

theorem glass_paid {f : Fuel} (ok : f.OK) (m : ∀ j, f.Uses (duetRow a j)) :
    (glass E a).Paid f := by
  have step : ((glass E a).step : ℝˢ) = step E ^ 12 := by standardize; exact Nat.cast_pow ..
  refine ⟨(glass_ready ..).1,fun i p h => ?_⟩
  obtain ⟨j,e⟩ : ∃ j, ifst p = duetRow a j := by
    standardize with h; exact Auger.locate _ _ _ _ h
  obtain ⟨t,h⟩ := m j
  rw [e,step]
  exact ⟨t,h,by rtrop [clock_bound (ok.cap h)]⟩

theorem glass_info : info (Panel E) ≤ Q 498 := by
  have h : info (Panel E) = 12 * hlog (step E) := by standardize; simp [Real.log_pow]
  trop

end

attribute [local instance] panelNonempty

variable
  (z : Archive) [z.Ukulele] [z.Printer] [z.PrinterOK] [z.Weld]
set_option linter.unusedSectionVars false

theorem glass_meter (a : Duet) : Strip.Meter (glass z.E a) 0 := by
  refine ⟨glass_ready .., by brief, by brief, glass_info _, le_rfl, by trop, ?_⟩
  have d := z.shadow_distance (glass z.E a).hide ice
    (by standardize; exact fun _ h => Auger.hide _ _ _ _ h)
  rw [ice_zero] at d
  rtrop

end Jamb
end Cipher
end OAI.NumberTheory.RankCircuits
