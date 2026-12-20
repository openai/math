module

public import OAI.NumberTheory.ShaFiniteness.Tape.GenSplit
public import OAI.NumberTheory.ShaFiniteness.Tape.SatAction
public import OAI.NumberTheory.ShaFiniteness.Tape.Overlap

/-!
# Growth of modules generated at a width

For generation from a module with prefix reflection, the radix decomposition of
generators gives an affine length function: the intersection of the two overlapping
generated parts consists exactly of the initial generators on the overlap. Its slope
is therefore the generic rank. This avoids derivatives.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter

variable {D : Script} {S : Square D} (t : Tape S) {T : S.Sections}

theorem span_mono' [t.Register] (h : S.Module T) : Monotone (t.span T) := by
  intro u v huv
  obtain ⟨c,hc,rfl⟩ := exists_nonneg_add_of_le huv
  unfold span
  rw [← t.generic_prefix (S.module_gen T u) hc]
  refine t.generic_mono ((S.forward_gc ..).mpr ?_)
  rw [((S.module_gen T (u+c)).backward Op.good_one (show _ ≤ c by simpa)).gen_le_iff,
    Square.backward, h.gen_self, ← Hom.gc]
  exact h.one huv

variable [t.Digits] {s d w : ℝ}

include t in
theorem gen_overlap (h : S.Module T) (hp : S.PrefixClosed T)
    (q) (hd : 0 ≤ d) (hw : s ≤ w) :
    (S.send 1 (s+d) (w+d)).map (S.gen T s (s+d)) ⊓
      (S.send (D.pow q d) w (w+d)).map (S.gen T s w) =
    (S.send (D.pow q d) s (w+d)).map (T s) := by
  rw [t.overlap q hd rfl hw le_rfl]
  congr 1
  apply le_antisymm
  · exact inf_le_right.trans ((Hom.comap_mono _ (h.gen_le s w)).trans_eq (hp hw))
  · rw [le_inf_iff,← Hom.gc,← Hom.gc]
    exact ⟨S.map_le_gen T (D.good_pow q hd) (D.scalar_pow ..) (D.wc_pow q hd le_rfl),
      S.map_le_gen T Op.good_one Op.scalar_one' (D.wc_one hw)⟩

include t in
theorem len_gen_add (h : S.Module T) (hp : S.PrefixClosed T)
    (hd : 0 ≤ d) (hw : s ≤ w) :
    len (T s) + len (S.gen T s (w+d)) = len (S.gen T s (s+d)) + len (S.gen T s w) := by
  obtain ⟨e,he,rfl⟩ := exists_nonneg_add_of_le hw
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have l := len_val ((S.send 1 (s+d) (s+e+d)).map (S.gen T s (s+d)))
    ((S.send (D.pow q d) (s+e) (s+e+d)).map (S.gen T s (s+e)))
  have hw' : s+d ≤ s+e+d := add_le_add_left hw d
  rw [t.gen_overlap h hp q hd hw,
    Hom.len_map_of_injective (S.send_pow_inj q hd hw'),
    ← S.gen_radix T q hd he (show s+e+d = s+d+e by ring),
    Hom.len_map_of_injective (S.send_one_inj hw'),
    Hom.len_map_of_injective (S.send_pow_inj q hd le_rfl)] at l
  exact l

variable [t.Register]

theorem len_gen' (h : S.Module T) (hp : S.PrefixClosed T) (hw : s ≤ w) :
    len (S.gen T s w) = len (T s) + (w - s) * len (t.span T s) := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le hw
  rw [add_sub_cancel_left,← sub_eq_iff_eq_add']
  have k := t.slope_generic (S.module_gen T s)
  apply le_antisymm
  · exact k.lower hd ((eventually_ge_atTop s).mono fun x hx => by
      linarith [t.len_gen_add h hp hd hx])
  · exact k.upper hd ((eventually_ge_atTop s).mono fun x hx => by
      linarith [t.len_gen_add h hp hd hx])

theorem len_support' (h : S.Module T) (hp : S.PrefixClosed T) (s w) :
    len (T s) + (w-s) * len (t.span T s) ≤ len (T w) := by
  rcases le_total s w with hw|hw
  · rw [← t.len_gen' h hp hw]
    exact len_mono (h.gen_le s w)
  let d := s-w
  have hd : 0 ≤ d := sub_nonneg.mpr hw
  have hs : s ≤ s+d := by simpa
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have l := len_val ((S.send 1 s (s+d)).map (T s))
    ((S.send (D.pow q d) s (s+d)).map (T s))
  rw [t.len_overlap_sections q h hp hd (add_sub_cancel w s) hw le_rfl,
    Hom.len_map_of_injective (S.send_one_inj hs),
    Hom.len_map_of_injective (S.send_pow_inj q hd le_rfl)] at l
  have m := len_mono (sup_le
    (S.map_le_gen T Op.good_one Op.scalar_one' (D.wc_one hs))
    (S.map_le_gen T (D.good_pow q hd) (D.scalar_pow ..) (D.wc_pow q hd le_rfl)))
  rw [t.len_gen' h hp hs] at m
  dsimp only [d] at l m
  linarith

namespace Proof

scoped instance generation : t.Generation where
  module_gen := S.module_gen
  gen_le h := h.gen_le
  gen_self h := h.gen_self
  len_gen h hp := t.len_gen' h hp
  len_support h hp := t.len_support' h hp
  span_mono := t.span_mono'
  gen_cover h _ _ hp _ _ _ hd := S.gen_cover h hp hd

end Proof
end OAI.NumberTheory.ShaFiniteness.Tape
