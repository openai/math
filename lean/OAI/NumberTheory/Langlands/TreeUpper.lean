module

public import OAI.NumberTheory.Langlands.Law.Ladder
public import OAI.NumberTheory.Langlands.Prefix
public import OAI.NumberTheory.Langlands.NFlag.Balanced
public import OAI.NumberTheory.Langlands.ArrayHead
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.CategoryTheory.Langlands.TensorScaling

/-! # Binary trees bound discrepancies -/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Finset NFlag

namespace NFlag

variable {A B : Ac} [Abel A] [Abel B] {I : Type*} [Finite I]
    {V : A} {m : ℕ} (F : NFlag m (Sb (copies I V)))

theorem array_AT {S R : AF A B} (η : AT S R) :
    Loss (bipro.map (fun _ => η.app V)) (F.array S) (F.array R) 0 := by
  have l : Loss (η.app _) (F.transport S) (F.transport R) 0 :=
    fun i => η.sends_sub (F.ge i)
  apply l.along
  apply bipro.ext_in
  intro i
  rw [Mor.seq_assoc, R.biproIso_hom_proj, ← η.natural, Mor.seq_assoc, bipro.map_proj,
    S.biproIso_hom_proj_seq]

variable [Tensor A]

theorem Loss.array_term (f : I → Mor V V) {K : A} (g : Mor K K)
    {d : ℕ} (h : Loss (bipro.map f) F F d) :
    Loss (bipro.map (fun i => f i ⊗ₐ g))
      (F.array (tRight K)) (F.array (tRight K)) d := by
  let η : AT (tRight K) (tRight K) :=
    { app := fun X => aid X ⊗ₐ g
      natural := by
        intro X Y t
        change (t ⊗ₐ aid K) ≫ₐ _ = _ ≫ₐ (t ⊗ₐ aid K)
        simp [tMap_seq_tMap] }
  have l := (h.array_map (tRight K)).seq (F.array_AT η)
  rw [bipro.map_seq_map,
    show (fun i => (tRight K).map (f i) ≫ₐ η.app V) = (fun i => f i ⊗ₐ g) from
      funext (fun i => show (f i ⊗ₐ aid K) ≫ₐ (aid V ⊗ₐ g) = _ by
        rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid])] at l
  exact l

omit [Tensor A] in
theorem loss_map_sum {ι : Type*} (f : ι → I → Mor V V)
    {d : ℕ} (h : ∀ t, Loss (bipro.map (f t)) F F d) (s : Finset ι) :
    Loss (bipro.map (fun i => ∑ t ∈ s, f t i)) F F d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, bipro.map_zero]
    exact loss_zero F F d
  | insert t _ ht ih =>
    simp_rw [sum_insert ht, bipro.map_add]
    exact (h t).add ih

end NFlag


namespace Law.Branch

open CategoryTheory.Langlands

variable {A : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  {ι : Type} [Fintype ι] {m n : ℕ} {V : A}

private noncomputable def pairProbe (x b : Probe A ι) :
    Mor (x.obj ⊗ₒ b.obj) (x.obj ⊗ₒ b.obj) :=
  ∑ i, x.arr i ⊗ₐ b.arr i

private theorem ker_mass (x b : Probe A ι) :
    mass (pairProbe x b).ker / len A (x.obj ⊗ₒ b.obj) = 1 - x.value b := by
  rw [mass_sb, eq_sub_iff_add_eq.mpr ((len A).ker_add_rk (pairProbe x b))]
  rw [len_tObj, sub_div, div_self (mul_pos x.pos b.pos).ne']
  rfl

private theorem range_mass (x b : Probe A ι) :
    mass (pairProbe x b).range / len A (x.obj ⊗ₒ b.obj) = x.value b := by
  rw [mass_sb, len_tObj]
  rfl

variable {F : NFlag m (Sb (copies (Leaves n) V))}
  {x : Leaves n → Probe A ι}
  (p : ∀ y, Port (x y).obj V)
  {d : ℕ} (h : ∀ i, Loss (bipro.map (fun y => (p y).insert ((x y).arr i))) F F d)
  {D : ℝ} (bal : ∀ o y, (F.head o y).Balanced (p y) D)
include h bal


private theorem upper_node (j : Fin n) (z : Lex (Leaves n))
    (b : Probe A ι) {t δ : ℝ}
    (left : ∀ y, node j y = z → y j = false → (x y).value b ≤ t)
    (right : ∀ y, node j y = z → y j = true → t + δ ≤ (x y).value b) :
    ∑ y ∈ univ.filter (fun y => node j y = z), δ * jump F j y ≤
      ∑ _y ∈ univ.filter (fun y => node j y = z), 2 * (d + 2*D) * len A V := by
  let K := b.obj
  let G := F.array (tRight K)
  let q y := (p y).tensor (.refl K)
  let a y := (q y).insert (pairProbe (x y) b)
  have l : Loss (bipro.map a) G G d := by
    simp only [a, q, pairProbe, map_sum, Port.insert_tensor, Port.insert_refl]
    apply G.loss_map_sum (fun i y => (p y).insert ((x y).arr i) ⊗ₐ b.arr i)
    intro i
    exact Loss.array_term F _ _ (h i)
  have hd (o) (y) :
      G.head o y = (F.head o y).transport (tRight K) :=
    head_array F (tRight_exact K) o y
  have hk (y) : (G.head (order n) y).slice (a y).ker ≤
      (1 - (x y).value b) * (G.head (order n) y).tr + D * len A (V ⊗ₒ K) := by
    rw [hd, ← ker_mass, ← Port.sub_ker]
    apply bal _ _ _ b.pos
  have hi (y) : (G.head (flipped j) y).slice (a y).range ≤
      (x y).value b * (G.head (flipped j) y).tr + D * len A (V ⊗ₒ K) := by
    rw [hd, ← range_mass, ← Port.sub_range]
    apply bal _ _ _ b.pos
  have step := node_bound G a d l (fun y => (x y).value b) j hk hi z left right
  have jp (y) : jump G j y = len A K * jump F j y := by
    rw [jump, jump, hd, hd]
    exact (pairScale_transport _ _ (tRight_scales K)).d1
  have lv : len A (tRight K V) = len A V * len A K := len_tObj ..
  simp only [jp,lv, ← mul_assoc] at step
  apply le_of_mul_le_mul_right _ (show 0 < len A K from b.pos)
  rw [sum_mul, sum_mul]
  simp_rw [mul_right_comm δ _ (len A K)]
  exact step



/-- Binary trees bound every level's discrepancy. -/
theorem discrepancy_le {δ : ℝ} (tree : IsTree δ Probe.value x) (j : Fin n) :
    δ * discrepancy F j ≤ 2 * (d + 2*D) * len A (copies (Leaves n) V) := by
  let t := univ.image (node j)
  have into (y : Leaves n) (hy : y ∈ univ) : node j y ∈ t := mem_image_of_mem _ hy
  rw [len_copies, mul_left_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const,
      discrepancy, mul_sum,
      ← sum_fiberwise_of_maps_to into, ← sum_fiberwise_of_maps_to into
        (fun _ => 2 * (d + 2*D) * len A V)]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨y,-,e⟩ := mem_image.mp hz
  obtain ⟨b,g⟩ := tree j y
  let L := univ.filter (fun l => node j l = z ∧ l j = false)
  have hL : L.Nonempty := by
    cases hy : y j
    · exact ⟨y, by simp [L,e,hy]⟩
    · exact ⟨toggle j y, by simp [L,e,hy]⟩
  obtain ⟨l,hl,maximal⟩ := exists_max_image L (fun l => (x l).value b) hL
  have el := (mem_filter.mp hl).2
  apply upper_node p h bal j z b (t := (x l).value b)
  · intro r er hr
    exact maximal _ (by simp [L,er,hr])
  · intro r er hr
    exact g l r (node_eq_iff.mp (el.1.trans e.symm)) (node_eq_iff.mp (er.trans e.symm))
      el.2 hr

end Law.Branch
end OAI.NumberTheory.Langlands

