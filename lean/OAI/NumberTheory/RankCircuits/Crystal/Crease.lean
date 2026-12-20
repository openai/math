module
public import OAI.NumberTheory.RankCircuits.Crystal.Bunch
public import OAI.NumberTheory.RankCircuits.Crystal.Descent
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet Stave
local notation "G" => Grid J.d

lemma root_sep {n : ℕ} {x : ℂ} (vn : v n = 1)
    (root : x ^ n = 1) (vx : r.p.B 0 x) (ne : x ≠ 1) :
    r.p.Tight 0 (x-1) := by
  have h : r.p.B 0 (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, x ^ j) :=
    Fog.bsum fun i _ => Fog.bsum fun j _ => vx.pow₀ j
  refine le_antisymm (vx.sub r.p.b1) ?_
  rw [r.p.r_zero]
  have k := mul_le_mul_of_nonneg_right (r.p.ble.mp h) ((v).nonneg (x-1))
  change v _ * v _ ≤ _ at k
  rw [←map_mul, Finset.sum_mul, one_mul] at k
  simpa only [geom_sum_mul,Finset.sum_sub_distrib,geom_sum_eq ne n, root,sub_self,
    zero_div,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,zero_sub,
    (v).map_neg,vn] using k

lemma straw :
    ∃ s : Fin (J.d^100) → ℂ, (∀ i, r.p.B 0 (s i)) ∧ (∀ i, s i ∈ J.S) ∧
      ∀ i j, i ≠ j → r.p.Tight 0 (s i - s j) := by
  set n := J.d^100
  obtain ⟨z,h⟩ : ∃ z : ℂ, IsPrimitiveRoot z n :=
    ⟨_,Complex.isPrimitiveRoot_exp n (by exact pow_ne_zero _ (NeZero.ne _))⟩
  let s (i : Fin n) := z^i.val
  have root (i) : s i ^ n = 1 := by unfold s; rw [pow_right_comm,h.pow_eq_one,one_pow]
  have vx (i) : r.p.Tight 0 (s i) := by
    rw [r.p.teq,←pow_left_inj₀ (r.p.v.nonneg _) zero_le_one
      (show n ≠ 0 by exact pow_ne_zero _ (NeZero.ne _)),←map_pow,root,map_one,one_pow]
  refine ⟨s, fun i => (vx i).down, fun i => J.adequate.roots _ ?_, fun i j ne => ?_⟩
  · obtain ⟨k,hk⟩ : n ∣ J.d^(256+E.ℓ) := pow_dvd_pow _ (by omega)
    change _ ^ (J.d ^ _) = 1
    rw [hk,pow_mul,root,one_pow]
  · have neq : s i ≠ s j := fun e => ne (Fin.ext (h.pow_inj i.isLt j.isLt e))
    have t := r.root_sep (n:=n) (x:=s i/s j) (by simp [n,r.unitM])
      (by rw [div_pow,root,root,div_one]) ((vx i).div (vx j)).down
      (mt (div_eq_one_iff_eq (vx j).ne).mp neq)
    simpa [sub_mul,(vx j).ne] using t.mul₀ (vx j)

lemma select {I O : Type*} [Fintype I] [Fintype O]
    (card : Fintype.card O < J.d^100) (L : O → (I → ℂ) →ₗ[ℂ] ℂ)
    (mem : ∀ z, (∀ i, z i ∈ J.S) → ∀ a, L a z ∈ J.S)
    (x) (hx : ∀ a, r.p.B 0 (L a x)) :
    ∃ y, (∀ i, y i ∈ J.S) ∧ (∀ a, r.p.B 0 (L a y)) ∧
      ∀ a, r.p.Tight 0 (L a x) → r.p.Tight 0 (L a y) := by
  classical
  let δ (i j : I) : ℂ := if i=j then 1 else 0
  let A a i := L a (δ i)
  have sub a i := mem (δ i) (by intro j; unfold δ; split <;> simp) a
  have eq a y : ∑ i, A a i * y i = L a y :=
    calc
      _ = L a (∑ i, y i • δ i) := by simp [A,mul_comm]
      _ = _ := congrArg (L a) (by ext; simp [δ])
  obtain ⟨s,b,m,h⟩ := r.straw
  simpa only [eq] using Fog.descend J.S (by simpa) s b m h Finset.univ A sub x
    (by simpa only [eq])

lemma qnat (j : ℕ) : r.p.Tight (16*j) (r.q.val^j) := by
  rw [← r.sq_val, ←pow_mul]
  simpa using r.p.ts.pow (16*j)

def rows {d e k} {I : Type*} (i : Cluster d e k → I) (t : G×G) :
    (I → ℂ) →ₗ[ℂ] ℂ where
  toFun x := mix J (x ∘ i) t
  map_add' x y := by simp [mix,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [mix,Function.comp_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum]
    simp only [mul_left_comm]

lemma rows_mem {d e k} {I : Type*} {x : I → ℂ} (hx : ∀ i, x i ∈ J.S)
    (i : Cluster d e k → I) (t) :
    rows (J:=J) i t x ∈ J.S := J.S.sum_mem fun _ _ => J.S.mul_mem (Stave.mem ..) (hx _)

open scoped SumMist

lemma crease {d e j n : ℕ} (hn : 0 < n)
    (hd : d+2 < J.d^2) (he : e+2 < J.d^2) (hj : j+16*n ≤ J.d^2)
    {f : G×G → ℂ} (mem : ∀ t, f t ∈ J.S) (val : ∀ t, r.p.B 0 (f t))
    (rep : (r.quad (j+16*n)).Fr (d,e) (fun t => r.s^j * f t)) :
    ∃ x : Cluster (d+2) (e+2) (16*n) → ℂ,
      ∃ y : Cluster (d+2) (e+2) (j+16*n) → ℂ,
      (∀ i, x i ∈ J.S) ∧ (∀ i, y i ∈ J.S) ∧
      (∀ i, r.p.B 0 (x i)) ∧ (∀ i, r.p.B 0 (r.q.val^j * y i)) ∧
      (∀ t, r.p.Tight 0 (mix J x t)) ∧
      ∀ t, r.p.Same (16*n) (mix J x t * f t) (mix J y t) := by
  obtain ⟨x,y,xb,yb,xu,k⟩ := r.harvest (by omega) hd he val rep
  let I := Cluster (d+2) (e+2) (16*n) ⊕ Cluster (d+2) (e+2) (j+16*n)
  let O := I ⊕ (G×G) ⊕ (G×G)
  have card : Fintype.card O < J.d^100 := by
    unfold O I
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, @Fintype.card_prod G G,Grid.card]
    mist only [Stave.count J hd.le he.le hj,
      Stave.count J hd.le he.le (show 16*n ≤ J.d^2 by omega),J.d_large]
  let Q (k : ℕ) : ℂ := r.q.val^k
  let L : O → (I → ℂ) →ₗ[ℂ] ℂ := Sum.elim
    (Sum.elim (fun i => LinearMap.proj (.inl i))
      (fun i => Q j • LinearMap.proj (.inr i)))
    (Sum.elim (rows Sum.inl)
      (fun t => (Q n)⁻¹ • (f t • rows Sum.inl t - rows Sum.inr t)))
  have mq i : Q i ∈ J.S := J.S.pow_mem (natCast_mem _ _) _
  have lm (z : I → ℂ) (m : ∀ i, z i ∈ J.S) (a) : L a z ∈ J.S := by
    rcases a with (i|i)|t|t
    · exact m (.inl i)
    · exact J.S.mul_mem (mq j) (m (.inr i))
    · exact rows_mem m Sum.inl t
    · exact J.S.mul_mem (J.S.inv_mem (mq n)) (J.S.sub_mem
        (J.S.mul_mem (mem t) (rows_mem m Sum.inl t)) (rows_mem m Sum.inr t))
  have q : r.p.Tight (16*n) (Q n) := r.qnat _
  have b (a) : r.p.B 0 (L a (Sum.elim x y)) := by
    rcases a with (i|i)|t|t
    · exact xb i
    · exact ((r.qnat j).down.mul (yb i)).mono (by omega)
    · exact (xu t).down
    · specialize k t
      rw [mul_comm _ (f t)] at k
      exact (q.inv.down.mul k).mono (by omega)
  obtain ⟨z,m,u,w⟩ := r.select card L lm _ b
  refine ⟨z ∘ Sum.inl,z ∘ Sum.inr, fun _ => m _, fun _ => m _,
    fun i => u (.inl (.inl i)), fun i => u (.inl (.inr i)),
    fun t => w (.inr (.inl t)) (xu t), fun t => ?_⟩
  rw [mul_comm _ (f t), Fog.Same, ←mul_inv_cancel_left₀ q.ne (_-_)]
  exact q.down.rmul (u (.inr (.inr t)))

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
