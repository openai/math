module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ledge
public import OAI.NumberTheory.RankCircuits.XL.Reef.Geometry
public import OAI.NumberTheory.RankCircuits.XL.Auto.Residue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
variable {p : Nat.Primes} {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {E E' : WeierstrassCurve ℚ} {V W : GRep p}

/-- Reduction of a lane modulo p^k. -/
def mask (p : Nat.Primes) (k : ℕ) : Lane p →+ Vec (ZMod (p.val^k)) where
  toFun v i := Auto.residue p k (v i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma mask_surjective (p : Nat.Primes) (k : ℕ) :
    Function.Surjective (mask p k) :=
  fun x => ⟨fun i => (x i).val, funext fun i =>
    (map_natCast (Auto.residue p k) _).trans (ZMod.natCast_zmod_val (x i))⟩

lemma mask_eq_zero (k : ℕ) (v : Lane p) :
    mask p k v = 0 ↔ ∃ w, v = (p.val^k : ℕ) • w := by
  have hv (i) : mask p k v i = 0 ↔ ∃ a, v i = (p.val^k : ℕ) • a := by
    change Auto.residue p k (v i) = 0 ↔ _
    rw [Auto.residue_eq_zero_iff]
    simp only [nsmul_eq_mul, Nat.cast_pow]
    rfl
  constructor
  · intro h
    choose w hw using fun i => (hv i).mp (congrFun h i)
    exact ⟨w,funext hw⟩
  · rintro ⟨w,rfl⟩
    exact funext fun i => (hv i).mpr ⟨w i,rfl⟩

lemma continuous_mask (p : Nat.Primes) (k : ℕ) :
    Continuous (mask p k) :=
  continuous_pi fun i => (Auto.continuous_residue p k).comp (continuous_apply i)

lemma mask_ext {v w : Lane p} (h : ∀ k, mask p k v = mask p k w) : v = w :=
  funext fun i => PadicInt.ext_of_toZModPow.mp (fun k => congrFun (h k) i)

lemma embedding_mask (p : Nat.Primes) :
    Topology.IsEmbedding (fun v : Lane p => fun k => mask p k v) :=
  ((continuous_pi (continuous_mask p)).isClosedEmbedding
    (fun _ _ h => mask_ext (congrFun h))).isEmbedding

open Filter
open scoped Topology

namespace Mesh
variable (m : Mesh p G)

lemma node_eq (k v w) : m.node k v = m.node k w ↔ mask p k v = mask p k w := by
  rw [← sub_eq_zero, ← map_sub, m.kernel, ← mask_eq_zero, map_sub, sub_eq_zero]

lemma node_smul (k v) (a : ℤ_[p]) :
    m.node k (a • v) = (Auto.residue p k a).val • m.node k v := by
  rw [← map_nsmul, node_eq]
  funext i
  change Auto.residue p k (a * v i) = Auto.residue p k ((Auto.residue p k a).val • v i)
  rw [nsmul_eq_mul,map_mul,map_mul,map_natCast,ZMod.natCast_zmod_val]

lemma detect {v w : Lane p} (h : ∀ k, m.node k v = m.node k w) : v = w :=
  mask_ext (fun k => (m.node_eq ..).mp (h k))

lemma compat_pow (k j v) : m.node k v = (p.val^j : ℕ) • m.node (k+j) v := by
  induction j with
  | zero => simp
  | succ j ih => rw [ih, pow_succ, mul_smul, ← Nat.add_assoc, ← m.compat (k+j)]

lemma separate {v w : Lane p} (h : v ≠ w) : ∀ᶠ k in atTop, m.node k v ≠ m.node k w := by
  obtain ⟨k,hk⟩ := not_forall.mp (mt m.detect h)
  filter_upwards [eventually_ge_atTop k] with n hn hnv
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hk (by rw [m.compat_pow k j v,m.compat_pow k j w,hnv])

lemma eventually_ne {v : Lane p} (h : v ≠ 0) : ∀ᶠ k in atTop, m.node k v ≠ 0 := by
  simpa using m.separate h

lemma zero_of_frequently {v : Lane p} (h : ∃ᶠ k in atTop, m.node k v = 0) : v = 0 :=
  of_not_not (fun hn => h (m.eventually_ne hn))

lemma thread (P : ℕ → G) (hP : ∀ k, (p.val^k : ℕ) • P k = 0)
    (hc : ∀ k, P k = p.val • P (k+1)) : ∃ v, ∀ k, m.node k v = P k := by
  let S (k) := {v | m.node k v = P k}
  have hd (k) : S (k+1) ⊆ S k :=
    fun v (hv : m.node (k+1) v = _) => show m.node k v = _ by rw [m.compat,hv,← hc]
  have hn (k) : (S k).Nonempty := m.full _ _ (hP k)
  have hcl (k) : IsClosed (S k) := by
    obtain ⟨v,hv⟩ := m.full _ _ (hP k)
    unfold S
    simp only [← hv, m.node_eq]
    exact isClosed_eq (continuous_mask p k) continuous_const
  obtain ⟨v,hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hn (hcl 0).isCompact hcl
  exact ⟨v,Set.mem_iInter.mp hv⟩

lemma thread_matrix (f : G →+ G) :
    ∃ A : Mat ℤ_[p], ∀ k v, m.node k (A *ᵥ v) = f (m.node k v) := by
  choose a ha using fun v => m.thread (fun k => f (m.node k v))
    (fun k => by rw [← map_nsmul,m.kill,map_zero])
    (fun k => by rw [m.compat,map_nsmul])
  let l : Lane p →ₗ[ℤ_[p]] Lane p :=
    { toFun := a
      map_add' := fun v w => m.detect fun k => by rw [ha,map_add,map_add,map_add,ha,ha]
      map_smul' := fun r v => m.detect fun k => by
        rw [ha,RingHom.id_apply,m.node_smul,m.node_smul,map_nsmul,ha] }
  refine ⟨LinearMap.toMatrix' l, fun k v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact ha v k

lemma galois (r : Mesh p (Pt (spread E QB))) :
    ∃ ρ : GQ →* Mat ℤ_[p], Continuous ρ ∧
      ∀ (g : GQ) k v, Pt.act (g : QB →+* QB) (r.node k v) = r.node k (ρ g *ᵥ v) := by
  choose A hA using fun g : GQ => r.thread_matrix (Pt.act g)
  have ho : A 1 = 1 := Matrix.ext_of_mulVec_single fun i =>
    r.detect fun k => by
      rw [hA, Matrix.one_mulVec]
      exact Pt.act_id _
  have hm (g h) : A (g*h) = A g * A h := Matrix.ext_of_mulVec_single fun i =>
    r.detect fun k => by rw [hA, ← Matrix.mulVec_mulVec, hA, hA, Pt.act_act]; rfl
  have hc (v) : Continuous (fun g => A g *ᵥ v) := by
    rw [(embedding_mask p).continuous_iff]
    refine continuous_pi fun k => continuous_iff_continuousAt.mpr fun g => ?_
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_eval _ g (r.node k v).x,eventually_eval _ g (r.node k v).y]
      with h hx hy
    change mask p k (A h *ᵥ v) = mask p k (A g *ᵥ v)
    rw [← r.node_eq, hA, hA]
    apply Pt.ext
    · simp
    · rw [Pt.x_act,Pt.x_act]; exact hx
    · rw [Pt.y_act,Pt.y_act]; exact hy
  refine ⟨⟨⟨A,ho⟩,hm⟩,continuous_matrix fun i j => ?_,fun g k v => (hA g k v).symm⟩
  have hj := hc (Pi.single j 1)
  simp only [Matrix.mulVec_single_one] at hj
  exact (continuous_apply i).comp hj

lemma pull (hG : Fibrous G) (hH : Fibrous H) (f : G →+ H) (hf : Function.Injective f)
    (r : Mesh p H) : ∃ r' : Mesh p G, ∀ k v, f (r'.node k v) = r.node k v := by
  choose x _ hx using fun k v => hG.reflect hH (pow_ne_zero k p.prop.ne_zero) f hf
    (Q := 0) (P := r.node k v) (by rw [r.kill,map_zero])
  let nodes k : Lane p →+ G :=
    ⟨⟨x k,hf (by rw [hx,map_zero,map_zero])⟩,
      fun v w => hf (by rw [hx,map_add,map_add,hx,hx])⟩
  have hc (k v) : x k v = p.val • x (k+1) v :=
    hf (by rw [map_nsmul,hx,hx,r.compat k v])
  have hk (k v) : x k v = 0 ↔ ∃ w, v = (p.val^k : ℕ) • w := by
    rw [← hf.eq_iff,hx,map_zero,r.kernel]
  have hl k P (hP : (p.val^k : ℕ) • P = (0:G)) : ∃ v, x k v = P := by
    obtain ⟨v,hv⟩ := r.full k (f P) (by rw [← map_nsmul,hP,map_zero])
    exact ⟨v,hf ((hx k v).trans hv)⟩
  exact ⟨⟨nodes,hc,hk,hl⟩,hx⟩

def push (hG : Fibrous G) (hH : Fibrous H) (f : G →+ H) (hf : Function.Injective f) :
    Mesh p H where
  node k := f.comp (m.node k)
  compat k v := (congrArg f (m.compat k v)).trans (map_nsmul ..)
  kernel k v := (map_eq_zero_iff f hf).trans (m.kernel k v)
  full k P hP := by
    obtain ⟨Q,hQ,rfl⟩ := hG.reflect hH (pow_ne_zero k p.prop.ne_zero) f hf
      (Q := 0) (P := P) (by rw [hP,map_zero])
    obtain ⟨v,rfl⟩ := m.full k Q hQ
    exact ⟨v,rfl⟩

end Mesh
end OAI.NumberTheory.RankCircuits.XL.Reef
