module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Diamond
public import OAI.NumberTheory.Langlands.StarRAM
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Step

/-! The spill inequality at one sticker. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open CategoryTheory.Langlands
open scoped Ac
open Depths

variable {C : Ac} [Abel C] [StarTensor C] {X Y Z : C} (f : Mor Z (X ⋆ₒ Y))

def baseline (a : Sb X) (c : Sb Y) :=
  f.pull (a.fence c)

variable [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [WindowTensor C]

lemma spill_project {h : ℝ} {x : Sb X} {u v : Sb Y} {U V : Sb Z}
    (hx : Killed h x.obj) (hu : Killed h u.obj) (hv : Killed h v.obj)
    (hU : f.push U = diamond h x u)
    (hV : f.push V = diamond h x v)
    (a : Sb X) (c : Sb Y) :
    gap U (baseline f a c ⊔ V) =
      gap (diamond h (a.proj.push x) (c.proj.push u))
          (diamond h (a.proj.push x) (c.proj.push v)) := by
  rw [← diamond_push _ _ hx hu, ← diamond_push _ _ hx hv,
    ← hU, ← hV, ← Mor.seq_push, ← Mor.seq_push,
    Mor.gap_gc, Mor.pull_push, Mor.ker_seq, sup_comm]
  rfl

variable [Subsingleton (Eval C)]

lemma spill_top {b : Tempo} (hb : b.Valid) {x a : Sb X} {t : Sb Y} {T : Sb Z}
    (hx : Killed b.H x.obj) (ht : Killed b.H t.obj)
    (hT : f.push T = diamond b.H x t) (ha : tail b.y x ≤ a)
    (c : Sb Y) :
    gap T (baseline f a c) ≤ crown x * gap (tail (b.x+b.w) t) c := by
  apply le_trans _ (diamond_truncated hb c ha ht)
  rw [← diamond_push _ _ hx ht, ← hT, ← Mor.seq_push]
  unfold baseline Sb.fence
  rw [← Mor.ker_seq, ← Mor.pull_bot, ← Mor.gap_gc,
    gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero]

lemma spill {b : Tempo} (hb : b.Valid)
    {x : Sb X} {u v t p : Sb Y} {U V T : Sb Z}
    (hx : Killed b.H x.obj) (ht : Killed b.H t.obj)
    (hu : u ≤ t) (hv : v ≤ t) (hp : p ≤ v)
    (hU : U ≤ T) (hV : V ≤ T)
    (fu : f.push U = diamond b.H x u)
    (fv : f.push V = diamond b.H x v)
    (ft : f.push T = diamond b.H x t)
    (a : Sb X) (c : Sb Y) (z : Sb Z)
    {S : ℝ} (hS : 0 ≤ S) (P : ℝ) :
    S * charge c u v b.x +
      P * (gap (tail b.y x) a - gap (tail (b.y+b.w) x) a) ≤
    gap U (z ⊔ V) -
      (gap (z ⊔ T) (baseline f (a ⊔ tail b.y x) c) - gap z (baseline f a c)) +
      b.w * (max (crown x) S * max (crown (p.proj.push u)) P) +
      (crown x + S) * gap (tail (b.x+b.w) t) c := by
  have hu' := killed_cut_mono ht hu
  have hv' := killed_cut_mono ht hv
  have h := diamond_middle hb hx hu' hv' a c hp S P
  rw [← spill_project f hx hu' hv' fu fv] at h
  have hm : baseline f a c ≤ baseline f (a ⊔ tail b.y x) c :=
    f.pull_mono (Sb.fence_mono le_sup_left le_rfl)
  have hr := h.trans (gap_reserve hm hU hV z)
  have hd := mul_le_mul_of_nonneg_left (charge_le c u v hu (b.x+b.w)) hS
  have he := spill_top f hb hx ht ft (a := a ⊔ tail b.y x) le_sup_right c
  linarith only [hr, hd, he]

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
