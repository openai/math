module
public import OAI.NumberTheory.ShaFiniteness.Wear.Paint
public import OAI.NumberTheory.ShaFiniteness.Initial.GaugeBook

/-!
# Transport of a layer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.GaugeBook
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Play
variable {u : Play} {S : Square u.d} {P : RCPortal u.venue S.W} (b : GaugeBook u S P)
  (hm : S.menu = ⊤) (s : S.menu)

theorem cut_play (T : u.d.Bop) (X) :
    (b.slip s).cold.cut ((u.playX (lip s.val) T).image X) =
    ((S.slot s).act T).map ((b.slip s).cold.cut X) := by
  rw [(b.slip s).cold.cut_image (b.slip s).cold, (b.slip s).playX]

include hm
theorem cut_clip (v : Option Stamp) (hv : ∀ t, v = some t → t.Thin s.val) :
    (b.slip s).cold.cut (u.clip s.val (depth u.d (std v))) = S.suffix s v := by
  cases v with
  | none =>
    rw [show depth u.d (std none) = 0 by unfold depth; standardize; rfl,
      u.clip_zero, (b.slip s).cold.cut_top]
    rfl
  | some w =>
    let t : S.menu := ⟨w, hm.symm ▸ Menu.mem_top _⟩
    have h : t.val.Thin s.val := hv w rfl
    rw [show depth u.d (std (some w)) = (lip t.val).m u.z.n by unfold depth; standardize; rfl,
      u.clip_thin h, S.suffix_some s h, (b.slip s).cold.cut_ker (b.slip t).cold, b.res h]

theorem cut_shadow {ι : Type} [Fintype ι] (A : Layer u.d s.val ι) :
    (b.slip s).cold.cut (u.shadow A) = S.curtain s A := by
  classical
  have e (t : Finset ι) (X : ι → (u.z.X (lip s.val)).Sub) :
      (b.slip s).cold.cut (t.sup X) = t.sup (fun i => (b.slip s).cold.cut (X i)) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sup_empty,Finset.sup_empty,(b.slip s).cold.cut_bot]
    | insert _ _ _ ih => rw [Finset.sup_insert,Finset.sup_insert,(b.slip s).cold.cut_sup,ih]
  rw [shadow,e,Finset.sup_eq_iSup,Square.curtain,Cabinet.web]
  exact iSup_congr fun i => by
    rw [iSup_pos (Finset.mem_univ i), shade, b.cut_play, b.cut_clip hm s _ (A.thin i)]

end OAI.NumberTheory.ShaFiniteness.Init.GaugeBook
