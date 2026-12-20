module

public import OAI.NumberTheory.ShaFiniteness.Tape.Basic
public import OAI.NumberTheory.ShaFiniteness.FS.Send
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.NeutralLattice

/-!
# Modules of sections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR
variable {D : Script}

namespace Square
variable (S : Square D)

/-- Degree zero at all widths. -/
def Neutral (T : S.Sections) : Prop := ∀ w, (S.V w).Neutral (T w)

@[simp] theorem module_top : S.Module ⊤ := fun _ _ _ _ _ _ => le_top

@[simp] theorem module_bot : S.Module ⊥ :=
  fun _ _ _ _ _ _ => (Hom.map_bot _).le

@[simp] theorem neutral_top : S.Neutral ⊤ := fun w => (S.neutral w).top

@[simp] theorem neutral_bot : S.Neutral ⊥ := fun w => (S.V w).neutral_bot

@[simp] theorem prefixClosed_top : S.PrefixClosed ⊤ :=
  fun _ _ _ => Hom.comap_top _

@[simp] theorem prefixClosed_bot : S.PrefixClosed ⊥ :=
  fun _ _ hw => Hom.ker_eq_bot.mpr (S.send_one_inj hw)

variable {S} {T U : S.Sections}

theorem Module.inf (h : S.Module T) (k : S.Module U) : S.Module (T ⊓ U) := by
  intro f hf hsc v w hw
  rw [Pi.inf_apply, Pi.inf_apply]
  exact le_inf ((Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
    ((Hom.map_mono _ inf_le_right).trans (k hf hsc hw))

theorem Module.sup (h : S.Module T) (k : S.Module U) : S.Module (T ⊔ U) := by
  intro f hf hsc v w hw
  rw [Pi.sup_apply, Pi.sup_apply, Hom.map_sup]
  exact sup_le_sup (h hf hsc hw) (k hf hsc hw)

theorem Neutral.inf (h : S.Neutral T) (k : S.Neutral U) : S.Neutral (T ⊓ U) :=
  fun w => (S.neutral w).inf (h w) (k w)

theorem Neutral.sup (h : S.Neutral T) (k : S.Neutral U) : S.Neutral (T ⊔ U) :=
  fun w => (S.neutral w).sup (h w) (k w)

theorem PrefixClosed.inf (h : S.PrefixClosed T) (k : S.PrefixClosed U) :
    S.PrefixClosed (T ⊓ U) := by
  intro v w hw
  rw [Pi.inf_apply, Hom.comap_inf, h hw,k hw]
  rfl

variable {ι : Sort*} {F : ι → S.Sections}

theorem Module.iSup (h : ∀ i, S.Module (F i)) : S.Module (⨆ i, F i) := by
  intro f hf hsc v w hw
  rw [iSup_apply,iSup_apply,Hom.map_iSup]
  exact iSup_mono fun i => h i hf hsc hw

theorem Module.iInf (h : ∀ i, S.Module (F i)) : S.Module (⨅ i, F i) := by
  intro f hf hsc v w hw
  rw [iInf_apply,iInf_apply]
  exact le_iInf fun i => ((S.send f v w).map_mono (iInf_le _ i)).trans (h i hf hsc hw)

theorem Neutral.iSup (h : ∀ i, S.Neutral (F i)) : S.Neutral (⨆ i, F i) := by
  intro w
  rw [iSup_apply]
  exact (S.neutral w).iSup fun i => h i w

theorem Neutral.iInf (h : ∀ i, S.Neutral (F i)) : S.Neutral (⨅ i, F i) := by
  intro w
  rw [iInf_apply]
  exact (S.neutral w).iInf fun i => h i w

theorem PrefixClosed.iInf (h : ∀ i, S.PrefixClosed (F i)) : S.PrefixClosed (⨅ i, F i) := by
  intro v w hw
  rw [iInf_apply,iInf_apply,Hom.comap_iInf]
  exact iInf_congr (fun i => h i hw)

/-! ## Prefix and radix -/

variable {v w : ℝ}

theorem Module.one (h : S.Module T) (hw : v ≤ w) :
    (S.send 1 v w).map (T v) ≤ T w :=
  h Op.good_one Op.scalar_one' (D.wc_one hw)

theorem Module.pow (h : S.Module T) (q) {d} (hd : 0 ≤ d) (hw : v + d ≤ w) :
    (S.send (D.pow q d) v w).map (T v) ≤ T w :=
  h (D.good_pow _ hd) (D.scalar_pow ..) (D.wc_pow _ hd hw)

theorem Module.len_mono (h : S.Module T) : Monotone (fun w => len (T w)) :=
  fun _ _ hw =>
    (Hom.len_map_of_injective (S.send_one_inj hw) _).symm.trans_le (OAI.NumberTheory.HeckeWeil.AR.len_mono (h.one hw))

theorem PrefixClosed.one (h : S.PrefixClosed T) (hw : v ≤ w) :
    (S.send 1 v w).map (T v) = (S.send 1 v w).range ⊓ T w := by
  rw [← Hom.map_comap,h hw]

theorem PrefixClosed.comap_inf (h : S.PrefixClosed T) (hw : v ≤ w) (U) :
    (S.send 1 v w).comap (U ⊓ T w) = (S.send 1 v w).comap U ⊓ T v := by
  rw [Hom.comap_inf,h hw]

/-! ## Generation -/

variable (S)

theorem map_le_gen (T) {f : D.R} (hf : f.Good D.n) (hsc : f.Scalar)
    (hw : v + f.cost D.n ≤ w) :
    (S.send f v w).map (T v) ≤ S.gen T v w :=
  le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hsc (le_iSup_of_le hw le_rfl)))

theorem le_gen (T s) : T s ≤ S.gen T s s := by
  simpa using S.map_le_gen T Op.good_one Op.scalar_one' (D.wc_one (le_refl s))

theorem gen_le_iff (T s w V) :
    S.gen T s w ≤ V ↔ ∀ f : D.R, f.Good D.n → f.Scalar → s + f.cost D.n ≤ w →
      (S.send f s w).map (T s) ≤ V := by
  simp [gen]

theorem module_gen (T s) : S.Module (S.gen T s) := by
  intro f hf hsc v w hw
  rw [(S.send f v w).gc, S.gen_le_iff]
  intro g hg hgs hv
  rw [← (S.send f v w).gc, ← Hom.comp_map, ← S.send_mul hf hg hw hv]
  exact S.map_le_gen _ (hf.mul hg) (hsc.mul hgs) (D.wc_mul hf hg hw hv)

theorem neutral_gen {T s} (h : (S.V s).Neutral (T s)) : S.Neutral (S.gen T s) := by
  intro w
  unfold gen
  refine (S.neutral w).iSup (fun f => (S.neutral w).iSup (fun hf =>
    (S.neutral w).iSup (fun _ => (S.neutral w).iSup (fun hw => ?_))))
  exact (S.neutral s).map (S.neutral w) (S.send_integral hf hw) h

variable {S}

theorem Module.gen_le_iff (h : S.Module U) (T s) :
    S.gen T s ≤ U ↔ T s ≤ U s := by
  refine ⟨fun k => (S.le_gen T s).trans (k s), fun k w => (S.gen_le_iff ..).mpr ?_⟩
  exact fun f hf hsc hw => ((S.send f s w).map_mono k).trans (h hf hsc hw)

theorem Module.gen_le (h : S.Module T) (s) : S.gen T s ≤ T :=
  (h.gen_le_iff ..).mpr le_rfl

theorem Module.gen_self (h : S.Module T) (s) : S.gen T s s = T s :=
  (h.gen_le s s).antisymm (S.le_gen T s)

end Square

namespace Tape
variable {S : Square D} (t : Tape S)

theorem le_sat_of_neutral {X : t.Cut} {T} (h : S.Module T) (hn : S.Neutral T)
    (k : t.generic T ≤ X) : T ≤ t.sat X :=
  le_iSup_of_le T (le_iSup_of_le h (le_iSup_of_le hn (le_iSup_of_le k le_rfl)))

theorem sat_mono : Monotone t.sat :=
  fun _ _ h => iSup_le fun _ => iSup_le fun hT => iSup_le fun hn =>
    iSup_le fun k => t.le_sat_of_neutral hT hn (k.trans h)

@[simp] theorem sat_top : t.sat ⊤ = ⊤ :=
  top_unique (t.le_sat_of_neutral S.module_top S.neutral_top le_top)

theorem neutral_sat (X) : S.Neutral (t.sat X) :=
  .iSup fun _ => .iSup fun _ => .iSup fun hn => .iSup fun _ => hn

theorem sat_module (X) : S.Module (t.sat X) :=
  .iSup fun _ => .iSup fun h => .iSup fun _ => .iSup fun _ => h

theorem sec_le_sat (B X) : t.sec B X ≤ t.sat X := fun _ => inf_le_right

theorem sec_le_sol (B X) : t.sec B X ≤ t.sol B := fun _ => inf_le_left

theorem sec_mono (B) : Monotone (t.sec B) :=
  fun _ _ h w => inf_le_inf le_rfl (t.sat_mono h w)

@[simp] theorem sec_top (B) : t.sec B ⊤ = t.sol B := by
  funext w
  rw [sec, t.sat_top]
  exact inf_top_eq _

end Tape
end OAI.NumberTheory.ShaFiniteness
