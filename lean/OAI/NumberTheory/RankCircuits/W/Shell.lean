module

public import OAI.NumberTheory.RankCircuits.WAPI
public import OAI.NumberTheory.RankCircuits.W.Slope

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open W Set
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {F : Frame S} {a d : ℝ}

/-- Gluing on finitely many shells. -/
lemma Action.shell_glue {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (act : Action S K A) (ha : 0 < a) {t : ℝ} (ht : 1 < t)
    {U : Set F.M} (hu : IsCell U) (hb : PosBand U) (x : A)
    (P : A → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (shell : ∀ (V : Set F.M), IsCell V → V ⊆ U → ∀ j : ℤ,
      V ⊆ strip (t^j*a) (t^(j+1)*a) → P (act.e F V x)) :
    P (act.e F U x) := by
  obtain ⟨l,r,hl,h⟩ := hb

  have t0 : 0 < t := one_pos.trans ht
  obtain ⟨i,hi,_⟩ := exists_mem_Ico_zpow (div_pos hl ha) ht
  obtain ⟨k,_,hk⟩ := exists_mem_Ico_zpow (div_pos (show 0 < max 1 r from
    lt_of_lt_of_le one_pos (le_max_left ..)) ha) ht
  suffices g : ∀ j : ℤ, i ≤ j → ∀ V : Set F.M, IsCell V → V ⊆ U →
      V ⊆ F.below (t^(j+1)*a) → P (act.e F V x) by
    apply g (max i k) (le_max_left ..) U hu Subset.rfl
    intro q hq
    exact (((h hq).2.trans_le (le_max_right ..)).trans
      ((div_lt_iff₀ ha).mp hk)).trans_le (by gcongr; exacts [ht.le,le_max_right ..])
  intro j hj
  induction j, hj using Int.leInduction with
  | base =>
    intro V hv sub high
    exact shell V hv sub i fun q hq =>
      ⟨((le_div_iff₀ ha).mp hi).trans_lt (h (sub hq)).1,high hq⟩
  | succ j hj ih =>
    intro V hv sub high
    have e : t^(j+1)*a ≠ 0 := by positivity
    rw [← act.hcut F hv e]
    apply add
    · exact ih _ (hv.inter (F.below_cell e)) (inter_subset_left.trans sub) inter_subset_right
    · exact shell _ (hv.inter (F.above_cell e)) (inter_subset_left.trans sub) (j+1)
        fun _ hq => ⟨hq.2,high hq.1⟩


namespace World
variable {α : Type} {w : World S p α} {f : α → Ainf p} {k : ℕ}

lemma Forward.wval (h : w.Forward) (F : Frame S) (f) :
    w.M.wact.Forward F (w.x.wval f) := by
  intro a ha
  have e : w.M.wact.e F (F.below a) (w.x.wval f) = 0 :=
    h F _ (F.below_cell ha.ne) ⟨a,ha,fun _ g => g⟩ f
  simpa only [e,zero_add] using w.M.wact.hsplit F ha.ne (w.x.wval f)

lemma Hit.slope {ha : 0 < a} (h : w.Hit (.shell p F a ha k) 0 d f)
    (hw : w.Forward) (hd : 0 ≤ d) (hf : ∀ i j, phi j (f i) = f i) :
    w.M.Slope F k d 0 (w.x.wval f) := by
  let l := WLabel.shell p F a ha k
  have s := (Model.clears_slope l.cell l.pos).mp h
  refine ⟨hw.wval F f,?_⟩
  intro U hu hb b ht
  rcases le_or_gt b 0 with hb'|hb'
  · exact deep_nonpos hb'
  have hp : PosBand U := by
    obtain ⟨_,r,g⟩ := hb
    refine ⟨b/(d+1),r,by positivity,fun q hq => ⟨(div_lt_iff₀ (by positivity)).mpr ?_,(g hq).2⟩⟩
    have : 0 < q.fst := pos_of_mul_pos_left (by linarith [ht q hq]) hd
    linarith [ht q hq]

  apply w.M.wact.shell_glue ha (q_gt p) hu hp _ (Deep k b) (fun _ _ => Deep.add)
  intro V hv sub j sh
  have t := Model.scale_pos p j
  have sv : V ⊆ ((p.val:ℝ)^j) • l.U := by
    intro q hq
    obtain ⟨r,rfl⟩ : ∃ r, ((p.val:ℝ)^j) • r = q :=
      ⟨_,smul_inv_smul₀ t.ne' _⟩
    obtain ⟨g,g'⟩ := sh hq
    rw [zpow_add_one₀ (q_pos p).ne',mul_assoc] at g'
    exact smul_mem_smul_set ⟨(mul_lt_mul_iff_right₀ t).mp g,(mul_lt_mul_iff_right₀ t).mp g'⟩
  rw [← w.M.wact.e_subset F hv (l.cell.smul t) sv]
  have s' := s.phi j
  rw [mul_zero,w.M.phi_e l.F l.cell,w.x.phi_wval,show (fun i => phi j (f i)) = f from
    funext (fun i => hf i j)] at s'
  exact s'.deep V hv (hb.mono sub) b (fun q h => ht q (sub h))

end World

end OAI.NumberTheory.RankCircuits.Spectrum

namespace OAI.NumberTheory.RankCircuits.W
open Real Filter Topology
variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A] {x : W p A} {h : ℝ}


lemma Deep.norm_le {k : ℕ} (hx : Deep k h x) :
    ‖ghost 0 x‖ ≤ max (exp (-h)) (((p.val:ℝ)⁻¹)^k) := by
  induction k generalizing x with
  | zero => rw [pow_zero]; exact le_max_of_le_right (norm_ghost_le ..)
  | succ k ih =>
    obtain ⟨y,hy⟩ := head_dvd x
    have h1 := (deep_succ.mp hx).1
    have ht : Deep (k+1) h (head x) := by
      rw [deep_succ,show D (head x) = 0 from head_teich x,High,(head_teich x).head]
      exact ⟨h1,deep_zero⟩
    have hd : Deep k h y := by
      rw [← deep_p_mul,← hy]
      exact hx.sub ht
    nth_rw 1 [sub_eq_iff_eq_add'.mp hy]
    rw [map_add,map_mul,map_natCast]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (le_max_of_le_left h1) ?_)
    rw [norm_p_mul,pow_succ']
    rcases le_max_iff.mp (ih hd) with g|g
    · exact le_max_of_le_left ((mul_le_of_le_one_left (norm_nonneg _)
        (inv_lt_one_of_one_lt₀ (q_gt p)).le).trans g)
    · exact le_max_of_le_right (by gcongr)

lemma norm_le_of_deep (hx : ∀ k, Deep k h x) :
    ‖ghost 0 x‖ ≤ exp (-h) := by
  obtain ⟨k,hk⟩ := ((inv_pow_tendsto p).eventually (ge_mem_nhds (exp_pos (-h)))).exists
  exact (hx k).norm_le.trans (max_le le_rfl hk)

end OAI.NumberTheory.RankCircuits.W
