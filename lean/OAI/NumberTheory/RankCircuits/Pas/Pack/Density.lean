/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Switch

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA HX Growth

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {S : Obj.{0}}

@[internal] def density [HIdx S] (c : Swatch S) : ℝˢ :=
  ★ᵢ[S]((∑ s, if c s then (1:ℝ) else 0) / Fintype.card S)

lemma density_hexpect [HIdx S] [Nonempty S] (c : Swatch S) :
    hexpect (HDist.unif S) (fun s => if c s = std true then (1:ℝˢ) else 0) =
      density c := by
  standardize; rw [FProb.eval_uniform]
  unfold Fintype.card
  congr!

lemma density_rexpect_mul [Testable S] [HIdx S] [Nonempty S] (c : Swatch S) (x : G.R) :
    rexpect (HDist.unif S) (fun s => if c s = std true then x else 0) =
      x * G.res (density c) := by
  let y (s : S) := if c s = std true then (1:ℝˢ) else 0
  let z (s : S) := if c s = std true then (1:G.R) else 0
  have e : rexpect (HDist.unif S) z = G.res (density c) := by
    have p : z = (fun s => G.res (y s)) := by funext s; unfold z y; split <;> simp
    rw [p, rexpect, reval_res (G:=G) (HDist.measure (HDist.unif S)) (g:=y)
      (by unfold y; legal) (by intro s; unfold y; split <;> trop)]
    exact congrArg _ (density_hexpect c)
  rw [← e, rexpect, rexpect, ← reval_mul (HDist.measure (HDist.unif S)) (f:=z) x (by unfold z; legal)]
  apply congrArg; funext s; unfold z; split <;> simp

lemma end_rank_zero : Hom.rank (0 : X.End) = 0 := by
  have h : Hom.range (0 : X.End) = ⊥ := by
    ext; rw [Hom.mem_range]; simp [eq_comm]
  rw [Hom.rank,h,Obj.Sub.dim_bot]

lemma end_rank_one : Hom.rank (1 : X.End) = X.dim :=
  (1 : X.Aut).injective.rank

namespace Board.Covers
variable [HIdx S] {b : Board S X} {ok} (h : b.Covers ok)
include h

lemma image_mask_le {P : zMat S} (hp : ok P)
    {c d : Swatch S} (hf : Fits P c d) :
    (b.seat P).image (b.mask c).range ≤ (b.mask d).range := by
  rw [Hom.image_le_iff]
  intro x hx
  obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
  rw [← Hom.mul_apply, h.slide_mask hp hf, Hom.mul_apply]
  exact Hom.apply_mem_range ..

lemma range_mask_le {c d : Swatch S} (hle : ∀ i, c i = std true → d i = std true) :
    (b.mask c).range ≤ (b.mask d).range := by
  rw [← h.mask_mul_of_le hle, Obj.Sub.le_iff]
  intro x hx
  obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
  rw [Hom.mul_apply]
  exact Hom.apply_mem_range ..

lemma rank_mask [Testable S] [Nonempty S] (hl : G.Mod (hlog (hcard S))) (c : Swatch S) :
    (b.mask c).rank = X.dim * G.res (density c) := by
  have t := h.pack_sub hl (U := fun c => (b.mask c).range) (by legal)
    (fun _ _ _ hp => h.image_mask_le (h.cheap (by rw [hp]; trop))) c
  rw [Hom.rank,t, ← density_rexpect_mul]
  apply congrArg; funext s
  rw [← Hom.rank]
  obtain e|e : c s = std true ∨ c s = std false := by standardize; simp
  · rw [ite_eq_left e,e,h.mask_true,end_rank_one]
  · rw [e,ite_eq_right (by standardize; decide),h.mask_false,end_rank_zero]

end Board.Covers

@[internal] def lastRows (m k : ℕˢ) : Swatch (HFin m) :=
  ★(fun i => decide (m-k ≤ i.val))

lemma density_lastRows {m k : ℕˢ} (h : k ≤ m) :
    density (lastRows m k) = (k:ℝˢ) / m := by
  standardize with h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' h
  simp only [Nat.add_sub_cancel, decide_eq_true_eq,Fintype.card_fin]
  rw [Fin.sum_univ_add]
  simp [show ∀ i : Fin a, ¬ a ≤ i.val from fun i => i.isLt.not_ge]

lemma density_toggle [HIdx S] [Nonempty S] (c : Swatch S) :
    density (toggle c) = 1 - density c := by
  have h : Nonempty S := inferInstance
  standardize with h
  rw [eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib,
    div_eq_one_iff_eq (by positivity)]
  calc
    _ = ∑ _s : S, (1:ℝ) := Finset.sum_congr rfl fun s _ => by
      by_cases e : c s = true <;> simp [e]
    _ = _ := by simp

end OAI.NumberTheory.RankCircuits.Pas
