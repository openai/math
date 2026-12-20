module

public import OAI.NumberTheory.ShaFiniteness.Tape.Section
public import OAI.NumberTheory.ShaFiniteness.Tape.Slope

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D}

theorem Square.len_radix (S : Square D) (q) {v w u} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu : u = v+w) (U : (S.V v).obj.Cut) (V : (S.V w).obj.Cut) :
    len ((S.send 1 v u).map U ⊔ (S.send (D.pow q v) w u).map V) = len U + len V := by
  have a : v ≤ u := by simpa [hu]
  have b : w + v ≤ u := ((add_comm ..).trans hu.symm).le
  have l := len_val ((S.send 1 v u).map U) ((S.send (D.pow q v) w u).map V)
  rw [Hom.len_map_of_injective (S.send_one_inj a),
    Hom.len_map_of_injective (S.send_pow_inj q hv b), bot_unique (le_trans
      (inf_le_inf (Hom.map_le_range ..) (Hom.map_le_range ..)) (S.radix q hv hw hu).le),
    Cut.len_bot, zero_add] at l
  exact l

theorem Square.Module.len_add {T} (h : S.Module T) {v w} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    len (T v) + len (T w) ≤ len (T (v+w)) := by
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have a : v ≤ v + w := by simpa
  have b : w + v ≤ v + w := (add_comm ..).le
  refine le_trans ?_ (OAI.NumberTheory.HeckeWeil.AR.len_mono (sup_le (h.one a) (h.pow q hv b)))
  exact (S.len_radix q hv hw rfl _ _).ge

namespace Tape

theorem rank_eq {L : Type*} [RankLat L] {X Y : L} (h : X ≤ Y) (k : len Y ≤ len X) : X = Y :=
  eq_of_len_eq h ((len_mono h).antisymm k)

theorem rank_iSup_le {L : Type*} [RankLat L] {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {U : ι → L} (hm : Monotone U) {r} (h : ∀ i, len (U i) ≤ r) :
    len (⨆ i, U i) ≤ r :=
  le_of_tendsto (continuous_len.continuousAt.tendsto.comp (tendsto_atTop_iSup hm)) (.of_forall h)

variable (t : Tape S) [t.Register]
variable {T : S.Sections}

theorem generic_inf' (U V) : t.generic (U ⊓ V) = t.generic U ⊓ t.generic V := by
  unfold generic
  rw [← t.take_inf]
  exact congrArg t.take (funext fun n => Hom.map_inf_of_injective (S.ev_long n).1 _ _)

theorem generic_sup' (U V) : t.generic (U ⊔ V) = t.generic U ⊔ t.generic V := by
  unfold generic
  rw [← t.take_sup]
  exact congrArg t.take (funext fun _ => Hom.map_sup ..)

theorem len_generic_of_slope {r} (h : Slope (fun w => len (T w)) r) : len (t.generic T) = r := by
  refine t.len_take _ ?_
  refine (h.tendsto.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr
    (fun n => ?_)
  rw [Square.evalLong,Hom.len_map_of_injective (S.ev_long n).1]
  rfl

theorem slope_generic (h : S.Module T) : Slope (fun w => len (T w)) (len (t.generic T)) := by
  obtain ⟨r,hr⟩ := Slope.exists_superadditive (Cut.len_nonneg _) h.len_mono
    (fun _ _ => h.len_add) (fun _ hw => S.V_len_le hw _)
  rwa [t.len_generic_of_slope hr]

theorem len_le_generic' (h : S.Module T) {w} (hw : 0 ≤ w) :
    len (T w) ≤ w * len (t.generic T) :=
  (t.slope_generic h).lower hw (by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact h.len_add hx hw)

theorem len_generic_le (h : S.Module T) {r} (k : ∀ w, 0 ≤ w → len (T w) ≤ w * r) :
    len (t.generic T) ≤ r :=
  (t.slope_generic h).le (Slope.linear _) ((eventually_ge_atTop 0).mono k)

theorem generic_iSup {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {U : ι → S.Sections} (hm : Monotone U) (h : ∀ i, S.Module (U i)) :
    t.generic (⨆ i, U i) = ⨆ i, t.generic (U i) := by
  refine (rank_eq (iSup_le fun i => t.generic_mono (le_iSup U i))
    (t.len_generic_le (.iSup h) ?_)).symm
  intro w hw
  rw [iSup_apply]
  refine rank_iSup_le (fun _ _ e => hm e w) (fun i => (t.len_le_generic' (h i) hw).trans ?_)
  exact mul_le_mul_of_nonneg_left (len_mono (le_iSup (fun j => t.generic (U j)) i)) hw

/-- The join of all candidate modules is itself a candidate. -/
theorem generic_sat_le' (X) : t.generic (t.sat X) ≤ X := by
  let ι := {U : S.Sections // S.Module U ∧ S.Neutral U ∧ t.generic U ≤ X}
  have : Nonempty ι := ⟨⊥, S.module_bot, S.neutral_bot, (t.generic_bot.le.trans bot_le)⟩
  have : IsDirectedOrder ι := by
    constructor
    intro U V
    refine ⟨⟨U.val ⊔ V.val,U.property.1.sup V.property.1,U.property.2.1.sup V.property.2.1,?_⟩,
      le_sup_left (a := U.val), le_sup_right (b := V.val)⟩
    rw [t.generic_sup']
    exact sup_le U.property.2.2 V.property.2.2
  have e : t.sat X ≤ ⨆ i : ι, i.val :=
    iSup_le fun U => iSup_le fun hm => iSup_le fun hn => iSup_le fun k =>
      le_iSup (fun i : ι => i.val) ⟨U,hm,hn,k⟩
  refine (t.generic_mono e).trans ?_
  rw [t.generic_iSup (U := fun i : ι => i.val) (fun _ _ k => k) (fun i => i.property.1)]
  exact iSup_le fun i => i.property.2.2

theorem generic_sat' {X} (hX : t.Small X) : t.generic (t.sat X) = X := by
  obtain ⟨c,h⟩ := hX
  refine rank_eq (t.generic_sat_le' _) ((Slope.affine _ c).le
    (t.slope_generic (t.sat_module X)) (.of_forall fun w => ?_))
  exact sub_le_iff_le_add.mpr (h w)

theorem sat_inf' (X Y) : t.sat (X ⊓ Y) = t.sat X ⊓ t.sat Y := by
  refine le_antisymm (le_inf (t.sat_mono inf_le_left) (t.sat_mono inf_le_right))
    (t.le_sat_of_neutral ((t.sat_module X).inf (t.sat_module Y))
      ((t.neutral_sat X).inf (t.neutral_sat Y)) ?_)
  rw [t.generic_inf']
  exact inf_le_inf (t.generic_sat_le' X) (t.generic_sat_le' Y)

end Tape
end OAI.NumberTheory.ShaFiniteness
