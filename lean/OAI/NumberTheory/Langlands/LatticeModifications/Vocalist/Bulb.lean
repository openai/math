module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
public import OAI.NumberTheory.Langlands.Lot
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.NumberTheory.Langlands.LatticeModifications.SplitFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayDeliver
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Paying for a light

A chip is made of the scanner with its passive workers soldered on.
The cost of the workers in a window bound is their full lot.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vocalist

open CategoryTheory.Langlands

open scoped Ac
open Lab

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
variable {A B D : FB C} {ι : Type} [Fintype ι] {H : ℝ}

omit [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
private theorem width (hp : 0 < H) (S : Sb (gen C A)) :
    len C (win 1 A) - (len C).profile (genRed H S).quot 0 = rk S := by
  obtain ⟨X,Y,i,g,t,rfl⟩ := gen_lift_cut S
  let U := ((win H).map i).range
  let e := U.proj_epic.iso (t H).epic (U.ker_proj.trans (t H).exact.range)
  rw [genRed_range t.mono]
  change _ - (len C).profile U.quot 0 = (len (FG C)).rk _
  rw [(len C).profile_iso e, Length.profile_win, max_self, ite_eq_left hp,
    (len C).add (t 1), add_sub_cancel_right,
    (len (FG C)).rk_monic t.gen.monic, len_gen]


private theorem array (hp : 0 < H) (S : ι → Sb (gen C A)) (T : ι → Sb (gen C B))
    (e : IsoA (A ⊗ₒ B) D) (V : ι → Sb (gen C D))
    (hv : ∀ i, ((gen C).map e.hom).push ((S i).tensor (T i)) = V i)
    (r : ℝ) (hs : ∀ i, r ≤ rk (S i)) :
    r * rk (⨆ i, genRed H (T i)) ≤ rk (⨆ i, genRed H (V i)) := by
  have h := Rates.array_visible (m := r) B ⊥ Finset.univ
    (fun i => genRed H (S i)) (fun i => genRed H (T i))
    (fun i _ _ => (hs i).trans (width hp _).symm.le)
  simp [gap, Finset.sup_eq_iSup] at h
  apply h.trans
  let j := (win H).iso e
  have hv' i : genRed H (V i) = j.sub ((genRed H (S i)).tensor (genRed H (T i))) := by
    rw [← hv, genRed_push e.hom_isIso.strictMono, genRed_tensor]
    rfl
  simp_rw [hv', ← map_iSup]
  exact ((len C).sb_push_monic j.hom_monic _).ge

variable [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c} {m : Micro}

theorem workers (q : Vocalist R p C) (hr : q.vox.RankLaw)
    (x : Chip) (ha : q.vox.OnAir h x m)
    (t : TrimBits) (ht : t.scan = true)
    (T : ι → ∀ l, h.Songs p m l)
    (hc : ∀ i l, l ∈ t.leaves m → (T i l).Clear)
    (s : ℝ) (hp : 0 < H) {a : ℝ}
    (hs : a * m.leafTail s ≤ rk (⨆ i, genRed H (q.vox.leaf x (T i none) s))) :
    a * t.lot m s ≤ rk (⨆ i, genRed H (q.vox.chip x t (T i) s)) := by
  let t' : TrimBits := { t with scan := false }
  have cat : CatWords (t'.leaves m) {none} (t.leaves m) := by
    refine ⟨by simp [t'],?_⟩
    ext (_ | w) <;> simp [t',ht]
  have lot : t.lot m s = t'.lot m s * m.leafTail s := by
    unfold TrimBits.lot
    rw [← cat.eq, Finset.prod_union cat.disj, Finset.prod_singleton]
    rfl
  rw [lot, mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hs (t'.lot_pos ..).le).trans
  let f := h.leafLab R x m
  let g : Gate ((h.keptLab R x m t').prod (f none)) (h.keptLab R x m t) :=
    ((Gate.refl _).prod (stack.single f none).symm).trans (stack.merge f cat)
  refine array hp (fun i => q.vox.chip x t' (T i) s) _ (q.rep.solder g) _ ?_ _ ?_
  · intro i
    rw [q.solder]
    dsimp [g]
    rw [Weaver.act_trans, Weaver.act_prod, Weaver.act_refl]
    have E := q.vox.weave.tuck_merge (fun l => q.vox.leaf x (T i l) (m.fee s l)) cat
    rw [Weaver.tuck_single] at E
    exact E
  · intro i
    exact (hr.rk_chip _ _ _ _ (fun l hl => ha.taut (hc i l (cat.left hl)))).ge

end OAI.NumberTheory.Langlands.LatticeModifications.Vocalist
