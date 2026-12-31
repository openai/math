module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Horizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume

/-! Principal funds at all vertices, including vertex zero. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rooted
open _root_.CategoryTheory AG

variable {p n : ℕ} [Fact p.Prime]

private lemma gap (i : Fin n) (r : ℝ) (hr : r ≤ (1/2) * p)
    (h : r ≤ 1 ∨ i.val + 1 = n) :
    r ≤ legGap p (fun j => ((n + j.val : ℕ) : ℝ)) i := by
  apply legGap_lower
  · intro j hj
    obtain h|h := h
    · exact (add_le_add le_rfl h).trans (by exact_mod_cast (show n+i.val+1 ≤ n+j.val by omega))
    · omega
  intro j
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hi : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  push_cast
  nlinarith [show (0:ℝ) ≤ i.val by positivity, show (0:ℝ) ≤ j.val by positivity]

variable {R : Roster} {S : Shape R} {l : ℕ} (h : S.Rooted l) (hl : 1 ≤ (l : ℕ∞))

private lemma carve {X : Space R.k} {G : GD X} {ι : Type} [Fintype ι]
    (a : ι → EPicR G) (ha : ∀ i, a i ∈ G.weak)
    {x : EPicR G} (i : ι) (hi : a i - x ∈ G.weak) : (∑ j, a j) - x ∈ G.weak := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_assoc]
  exact add_mem (sum_mem fun j _ => ha j) hi

include h

lemma principalWeak (i v) :
    EPicR.pull (S.forgetMap hl) (S.widthPrice S.principal)
    - (1/2:ℝ) • EPicR.pull (S.forgetMap hl) (S.vertexClass i v) ∈ (S.gd l).weak := by
  rw [show S.widthPrice S.principal = ∑ j, S.slotPrice j (fun t => S.principal ⟨j,t⟩) from rfl]
  rw [map_sum]
  refine carve (R := R) _ (fun j => h.slot hl j (S.valid_principal j)) i ?_
  let f := EPicR.pull (S.forgetMap hl)
  let w := fun t => S.principal ⟨i,t⟩
  have succ (t : Fin (S.profile i).word.length) (r : ℝ) (hr : r ≤ (1/2) * R.p)
      (ht : r ≤ 1 ∨ t.val + 1 = (S.profile i).word.length) :
      f (S.slotPrice i w) - r • f (S.vertexClass i t.succ) ∈ (S.gd l).weak := by
    simp only [slotPrice_eq_gap,map_sum,map_smul]
    refine carve (R := R) _ (fun s => ?_) (.inl t) ?_
    · exact (S.gd l).weak.smul_mem ((S.valid_principal i).panelGap_pos s).le
        (h.destination hl i s ((S.profile i).step s).factor).weak
    · rw [destinationPrice,← sub_smul]
      exact (S.gd l).weak.smul_mem (sub_nonneg.mpr (gap t r hr ht)) (h.vertexWeak hl i t.succ)
  have hp : (2:ℝ) ≤ R.p := by exact_mod_cast (Fact.out : R.p.Prime).two_le
  induction v using Fin.cases with
  | succ t => exact succ t _ (by linarith) (.inl (by norm_num))
  | zero =>
    by_cases e : (S.profile i).word.length = 0
    · have : IsEmpty (Fin (S.profile i).word.length) := by rw [e]; infer_instance
      rw [vertexClass,pricePath_zero,Finset.univ_eq_empty,Finset.sum_empty,smul_zero,
        map_zero,smul_zero,sub_zero]
      exact h.slot hl i (S.valid_principal i)
    let t : Fin (S.profile i).word.length := ⟨(S.profile i).word.length - 1,by omega⟩
    have ht : t.val + 1 = (S.profile i).word.length := by dsimp [t]; omega
    have z : S.vertexClass i 0 = (R.p:ℝ) • S.vertexClass i t.succ := by
      rw [show t.succ = Fin.last _ from Fin.ext ht,Nat.cast_smul_eq_nsmul]
      exact pricePath_cycle R.p _ (Fact.out : R.p.Prime).one_lt
    rw [z,map_smul,smul_smul]
    exact succ t _ le_rfl (.inr ht)

lemma principalVertex (i v e) :
    ((EQC.pull (S.forgetMap hl)).obj (S.vertexCoin i v e).eqc).Funds R.p
      (EPicR.pull (S.forgetMap hl) (S.widthPrice S.principal)) (1/2) :=
  ⟨_,h.vertex hl i v e,h.principalWeak hl i v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rooted
