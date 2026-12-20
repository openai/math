module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Gulf

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

variable {P Q : Pt (gulf W)}

def Still (x : QL q) := ∀ g ∈ inertia q, g x = x

def Quiet (P : Pt (gulf W)) := ∀ g ∈ inertia q, ride g P = P

lemma Quiet.x (h : Quiet P) : Still P.x :=
  fun g hg => by rw [← ride_x,h g hg]
lemma Quiet.y (h : Quiet P) : Still P.y :=
  fun g hg => by rw [← ride_y,h g hg]
lemma Quiet.dy (h : Quiet P) : Still P.dy :=
  fun g hg => by rw [← ride_dy,h g hg]

lemma Quiet.act (h : Quiet P) (g : GLoc q) : Quiet (ride g P) := by
  intro s hs
  rw [← ride_mul, show s*g = g*(g⁻¹*s*g) by rw [← mul_assoc,mul_inv_cancel_left],
    ride_mul,h _ (Subgroup.Normal.conj_mem' inferInstance _ hs g)]

lemma Quiet.chord (hp : Quiet P) (hq : Quiet Q) {m} (h : Pt.Chord P Q m) : Still m := by
  intro g hg
  by_cases hx : P.x = Q.x
  · obtain rfl := h.eq_of_x hx
    have hx : g P.dx = P.dx := by
      have e (a : ℤ_[q]) : g (algebraMap ℤ_[q] (QL q) a) = algebraMap ℤ_[q] (QL q) a := by
        rw [IsScalarTower.algebraMap_eq ℤ_[q] ℚ_[q] (QL q),RingHom.comp_apply,g.commutes]
      simp only [Pt.dx,map_sub,map_mul,map_add,map_ofNat,map_pow,
        hp.x g hg,hp.y g hg,gulf,map_a₁,map_a₂,map_a₄,e]
    apply mul_right_cancel₀ ((Pt.dy_eq_zero_iff h.left).not.mpr h.ne)
    rw [h.tangent_eq, ← hx, ← h.tangent_eq,map_mul,hp.dy g hg]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    have e := congrArg g h.through
    rw [map_mul,map_sub,map_sub,hp.x g hg,hp.y g hg,hq.x g hg,hq.y g hg] at e
    rw [e,h.through]

/-- p-power torsion. -/
def sprayTor (p : Nat.Primes) (W : WeierstrassCurve ℤ_[q]) : AddSubgroup (Pt (gulf W)) where
  carrier := {P | ∃ k : ℕ, (p.val^k : ℕ) • P = 0}
  zero_mem' := ⟨0,smul_zero _⟩
  add_mem' := by
    rintro P Q ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨l+k,by rw [pow_add,smul_add,mul_smul,hk,smul_zero,
      zero_add,mul_comm,mul_smul,hl,smul_zero]⟩
  neg_mem' := by
    rintro P ⟨k,hk⟩
    exact ⟨k,by rw [smul_neg,hk,neg_zero]⟩

lemma ride_tor (h : P ∈ sprayTor p W) (g : GLoc q) : ride g P ∈ sprayTor p W :=
  let ⟨k,hk⟩ := h
  ⟨k,by rw [← map_nsmul,hk,map_zero]⟩

/-- Unramified p-power torsion. -/
def cove (p : Nat.Primes) (W : WeierstrassCurve ℤ_[q]) : AddSubgroup (Pt (gulf W)) where
  carrier := {P | P ∈ sprayTor p W ∧ Quiet P}
  zero_mem' := ⟨AddSubgroup.zero_mem _,fun _ _ => map_zero _⟩
  add_mem' h k := ⟨AddSubgroup.add_mem _ h.1 k.1,fun g hg =>
    by rw [map_add,h.2 g hg,k.2 g hg]⟩
  neg_mem' h := ⟨AddSubgroup.neg_mem _ h.1,fun g hg => by rw [map_neg,h.2 g hg]⟩

lemma ride_cove (h : P ∈ cove p W) (g : GLoc q) : ride g P ∈ cove p W :=
  ⟨ride_tor h.1 g,h.2.act g⟩

def FixedLane (q : Nat.Primes) (V : GRep p) (v : Lane p) :=
  ∀ g ∈ inertia q, V.rho (loc q g) *ᵥ v = v

lemma all_fixed_iff : (∀ v, FixedLane q V v) ↔ V.Ur q := by
  refine ⟨fun h g hg => ext_of_mulVec_single (fun _ => by rw [h _ g hg,one_mulVec]),
    fun h _ g hg => ?_⟩
  rw [h g hg,one_mulVec]

namespace Buoy
variable (b : Buoy W V)
include b

lemma twice_preimage (h : P ∈ sprayTor p W) :
    ∃ j : ℕ, j • (P+P) = P := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨n,hn⟩ := b.odd_pow k
  exact ⟨n+1,by rw [← two_nsmul,← mul_smul,
    show (n+1)*2 = p.val^k + 1 by omega,add_smul,hk,zero_add,one_smul]⟩

lemma twice_ne (h : P ∈ sprayTor p W) (hp : P ≠ 0) : P+P ≠ 0 := by
  intro he
  obtain ⟨_,hj⟩ := b.twice_preimage h
  exact hp (by rw [← hj,he,smul_zero])

lemma cove_half (h : P ∈ cove p W) : ∃ Q ∈ cove p W, Q+Q = P := by
  obtain ⟨j,hj⟩ := b.twice_preimage h.1
  exact ⟨_,(cove p W).nsmul_mem h j, (smul_add j P P).symm.trans hj⟩

lemma node_tor (k v) : b.node k v ∈ sprayTor p W := ⟨k,b.kill k v⟩

lemma node_cove {v} (h : FixedLane q V v) (k) : b.node k v ∈ cove p W :=
  ⟨b.node_tor k v,fun g hg => by rw [b.action,h g hg]⟩

lemma infinite_cove (h : V.HasInv q) : (cove p W : Set (Pt (gulf W))).Infinite := by
  obtain ⟨v,hv,hv'⟩ := h
  intro hf
  apply hv
  refine b.detect fun k => ?_
  rw [map_zero]
  exact b.finite_thread_zero (AddMonoidHom.id _) v (hf.subset
    (Set.range_subset_iff.mpr (b.node_cove hv'))) k

/-- All nodes for a lane are smooth. -/
def Moored (v : Lane p) := ∀ k, b.node k v ∈ coast W

variable [(gulf W).IsElliptic]

lemma fixed {v} (hv : b.Moored v) : FixedLane q V v := by
  intro g hg
  apply b.detect
  intro k
  obtain ⟨P,hP⟩ := hv k
  apply (sea W).spec_inj (b.ink k) (b.kill ..) (b.kill ..) _ hP
  rw [← b.action]
  exact spec_inertia hg hP

omit b [(gulf W).IsElliptic] in
private lemma spec_zsmul {P' : Pt (isle W)} (h : (spray q).Spec P P') (n : ℤ) :
    (spray q).Spec (n • P) (n • P') := by
  rcases n with n|n
  · exact (sea W).spec_nsmul h n
  · exact (sea W).spec_neg ((sea W).spec_nsmul h (n+1))

lemma eigen (hh : Hinge (shoal W)) (hc : (shoal W).c₄ ≠ 0) {v} (hv : b.Moored v) :
    fro q V *ᵥ v = (q.val * (pitch (shoal W) : ℤ_[p])) • v := by
  apply b.detect
  intro k
  obtain ⟨P,hP⟩ := hv k
  refine (sea W).spec_inj (P' := Island.fr _ _ P) (b.ink k) (b.kill ..) (b.kill ..) ?_ ?_
  · rw [fro, ← b.action]; exact spec_frob hP
  · rw [hh.fr hc, show q.val * (pitch (shoal W) : ℤ_[p]) =
        ((q.val * pitch (shoal W) : ℤ) : ℤ_[p]) by simp,
      Int.cast_smul_eq_zsmul,map_zsmul]
    exact spec_zsmul hP _

end Buoy
end OAI.NumberTheory.RankCircuits.XL.Reef
