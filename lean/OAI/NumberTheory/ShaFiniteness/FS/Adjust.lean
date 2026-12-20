module

public import OAI.NumberTheory.ShaFiniteness.FS.Guard

/-!
# Adjusted lattices

A specializing map respecting powers and the protected cuts still
specializes after charging. Likewise if it sends base lattices
to a certain depth, this persists on adjusted lattices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]
namespace Square

variable (S : Square D)
  (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
  (B : S.tape.Hist) (s : S.menu)

variable (u : FinPlace D.K)

theorem adjust_mono : Monotone (S.adjust view B s u) := by
  induction B with
  | nil => exact monotone_id
  | cons m B ih =>
    intro L K h
    rw [adjust_cons, adjust_cons]
    split
    · exact Sub.part_mono le_rfl (ih h) ((S.slot s).shift_mono u m.d (ih h))
    · exact ih h

theorem adjust_down (L : ((S.slot s).loc u).Lat) (d) :
    S.adjust view B s u (L.down d) = (S.adjust view B s u L).down d := by
  induction B with
  | nil => rfl
  | cons m B ih =>
    rw [adjust_cons, adjust_cons, ih]
    split
    · rw [Board.shift_down, Sub.part_down]
    · rfl

theorem adjust_eq (h : B.At (fun v => v.1 ≠ u.1)) (L) :
    S.adjust view B s u L = L := by
  induction B with
  | nil => rfl
  | cons m B ih =>
    rw [adjust_cons, ite_eq_right (Ne.symm h.head), ih h.tail]

theorem bases_le_enfs : S.basesWith view B s u ≤ S.enfsWith view B s u :=
  S.adjust_mono view B s u ((S.slot s).le_enf u)

theorem enfs_eq (hu : Unram D.K u.1) : S.enfsWith view B s u = S.basesWith view B s u :=
  congrArg _ ((S.slot s).enf_eq hu)

variable {S B s u} {t : S.menu}


theorem sends_adjust {w w' f g}
    (hi : (S.slot s).Inter (S.slot t).toBoard f)
    (hg : ((S.slot s).can w).Sync ((S.slot t).can w') f u g)
    (h : ∀ m ∈ B, f.map (S.guard view s m u) ≤ S.guard view t m u)
    {L K} (hk : g.Sends L K) :
    g.Sends (S.adjust view B s u L) (S.adjust view B t u K) := by
  induction B with
  | nil => exact hk
  | cons m B ih =>
    obtain ⟨hm,h⟩ := List.forall_mem_cons.mp h
    rw [adjust_cons,adjust_cons]
    split
    · exact (hg.carries hm).part (ih h) (hi.sends_shift hg (ih h) m.d)
    · exact ih h

namespace Current

variable {Good : S.tape.Cut → Prop}
variable {view} (H : S.Current Good view B) (s)
include H

theorem avoids (hu : ¬ Unram D.K u.1) : B.At (fun v => v.1 ≠ u.1) :=
  H.active.imp fun _ h e => hu (e ▸ h)

theorem bases_ram (hu : ¬ Unram D.K u.1) : S.basesWith view B s u = (S.slot s).base u :=
  S.adjust_eq view B s u (H.avoids hu) _

theorem enfs_ram (hu : ¬ Unram D.K u.1) : S.enfsWith view B s u = (S.slot s).enf u :=
  S.adjust_eq view B s u (H.avoids hu) _

variable {T : D.Bop}


theorem hot_adjust (ht : T.Rat) (h : S.Honors B u T)
    {L K} (hk : ((S.slot s).hot u T).Sends L K) :
    ((S.slot s).hot u T).Sends (S.adjust view B s u L) (S.adjust view B s u K) :=
  S.sends_adjust view (fun q d => ((S.slot s).vert_pow_commute ht q d).symm.eq)
    ((S.slot s).sync ht 0 0 u)
    (fun m hm => H.core.stable_guard s (H.good m hm) ht (h m hm))
    hk

theorem sends_bases (ht : T.Rat) (h : S.Honors B u T) (hi : T.IntegralAt u.2)
    (hb : T.BlockConst u.2) :
    ((S.slot s).hot u T).Sends (S.basesWith view B s u) (S.basesWith view B s u) :=
  H.hot_adjust s ht h ((S.full s).base_maps ht u hi hb)

theorem sends_enfs (ht : T.Rat) (h : S.Honors B u T) (hi : T.IntegralAt u.2) :
    ((S.slot s).hot u T).Sends (S.enfsWith view B s u) (S.enfsWith view B s u) :=
  H.hot_adjust s ht h ((S.full s).enf_maps ht u hi)

theorem sends_bases_unram (ht : T.Rat) (h : S.Honors B u T) (hu : Unram D.K u.1)
    (hi : T.IntegralAt u.2) :
    ((S.slot s).hot u T).Sends (S.basesWith view B s u) (S.basesWith view B s u) :=
  H.hot_adjust s ht h ((S.full s).sends_base_unram ht hu hi)


theorem sends_down (ht : T.Rat) (h : S.Honors B u T) {L : ((S.slot s).loc u).Lat} {d}
    (hk : ((S.slot s).hot u T).Sends L (L.down d)) :
    ((S.slot s).hot u T).Sends (S.adjust view B s u L) ((S.adjust view B s u L).down d) := by
  rw [← adjust_down]
  exact H.hot_adjust s ht h hk

theorem sends_lo (ht : T.Rat) (h : S.Honors B u T) {d} (hi : T.DivAt u.2 d) :
    ((S.slot s).hot u T).Sends (S.basesWith view B s u)
      ((S.basesWith view B s u).down (s.val.lo u.1 d - s.val.ram D u.1)) :=
  H.sends_down s ht h ((S.full s).sends_lo ht hi)

theorem splitLat_enfs (u) : (S.slot s).SplitLat u (S.enfsWith view B s u) :=
  fun _ => H.sends_enfs s (D.rat_proj _) (H.honors_proj _ _) ((D.good_proj _).integralAt _)

theorem splitLat_bases (hu : Unram D.K u.1) :
    (S.slot s).SplitLat u (S.basesWith view B s u) := by
  rw [← S.enfs_eq view B s u hu]
  exact H.splitLat_enfs s u

end Current


theorem Honors.mul {T U : D.Bop} (h : S.Honors B u T) (k : S.Honors B u U)
    (ht : T.Rat) (hu : U.Rat) : S.Honors B u (T*U) := by
  intro m hm σ e
  change (S.tape.act (T σ * U σ)).map m.X ≤ m.X
  rw [S.tape.act_mul (ht σ) (hu σ), Stage.Obj.Hom.mul_map]
  exact ((S.tape.act (T σ)).map_mono (k m hm σ e)).trans (h m hm σ e)

namespace Current

variable {Good : S.tape.Cut → Prop}
variable {view} (H : S.Current Good view B) (s) {T : D.Bop}
include H

theorem sends_shift_enfs (ht : T.Rat) (h : S.Honors B u T) {d} (hi : T.DivAt u.2 d) :
    ((S.slot s).hot u T).Sends (S.enfsWith view B s u)
      ((S.slot s).shift u d (S.enfsWith view B s u)) := by
  intro x hx
  rw [Board.mem_shift, ← Hom.mul_apply, Board.power,
    ← Board.hot_mul _ (D.rat_lift (D.rat_pow ..)) ht]
  exact H.sends_enfs s ((D.rat_lift (D.rat_pow ..)).mul ht)
    ((H.honors_pow _ _ _).mul h (D.rat_lift (D.rat_pow ..)) ht) hi hx



theorem sends_shift_unram (ht : T.Rat) (h : S.Honors B u T) (hu : Unram D.K u.1)
    {d} (hi : T.DivAt u.2 d) :
    ((S.slot s).hot u T).Sends (S.basesWith view B s u)
      ((S.slot s).shift u d (S.basesWith view B s u)) := by
  rw [← S.enfs_eq view B s u hu]
  exact H.sends_shift_enfs s ht h hi

theorem sends_shift_bases (ht : T.Rat) (h : S.Honors B u T)
    {d} (hi : T.DivAt u.2 d) (hb : T.BlockConst u.2) :
    ((S.slot s).hot u T).Sends (S.basesWith view B s u)
      ((S.slot s).shift u d (S.basesWith view B s u)) := by
  by_cases hu : Unram D.K u.1
  · exact H.sends_shift_unram s ht h hu hi
  · rw [H.bases_ram s hu]
    exact (S.full s).sends_shift_base ht hi hb

end Current
end Square
end OAI.NumberTheory.ShaFiniteness
