module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Bow
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Interval

/-!
# Rank-two bridges over the perfected interval
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG CategoryTheory

variable {p n : ℕ} [Fact p.Prime]
  {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
  {L M P Q : Lat p n K} {v w : Lat.Vec p n K}

local notation "Te" => WittVector.teichmuller p

private lemma gem (h : Lat.Down 1 L M) (N : Lat.Sub p n K) (hn : M.sub ≤ N)
    (hv : v ∈ L.sub) (hv' : v ∉ M.sub) (hvn : v ∈ N) : L.sub ≤ N := by
  obtain ⟨P,hp⟩ := Lat.between (A := M) (B := L) (le_inf hn h.le) inf_le_right
  have a : M < P := lt_of_le_not_ge
    (show M.sub ≤ P.sub by rw [hp]; exact le_inf hn h.le)
    (fun h => hv' (h (show v ∈ P.sub by rw [hp]; exact ⟨hvn,hv⟩)))
  have eq : P = L := Lat.eq_of_le_mass
    (show P.sub ≤ L.sub by rw [hp]; exact inf_le_right)
    (by have := Lat.strictMono_mass a; have := h.mass; omega)
  rw [← eq, hp]
  exact inf_le_left

lemma mid_eq (h : Lat.Down 1 P M) (h' : Lat.Down 1 Q M) (hv : v ∉ M.sub)
    (a : v ∈ P.sub) (b : v ∈ Q.sub) : P = Q :=
  le_antisymm (gem h Q.sub h'.le a hv b) (gem h' P.sub h.le b hv a)

private lemma down_one (a : M ≤ L) (b : L.mass - M.mass = 1) : Lat.Down 1 L M := by
  obtain ⟨N,h,hn⟩ := Lat.cut
    (show M.sub < L.sub from (show M < L from lt_of_le_of_ne a (by rintro rfl; omega)))
  rwa [Lat.eq_of_le_mass (show M ≤ N from hn) (by have := h.mass; omega)]

lemma diamond (h : Lat.Down 1 L P) (h' : Lat.Down 1 L Q) (ne : P ≠ Q) :
    Lat.Down 1 P (P ⊓ Q) ∧ Lat.Down 1 Q (P ⊓ Q) ∧
    ∃ v ∈ P.sub, ∃ w ∈ Q.sub, Bow L (P ⊓ Q) v w := by
  have hp := h.mass
  have hq := h'.mass
  obtain ⟨v,hv,hv'⟩ := SetLike.not_le_iff_exists.mp (show ¬ P.sub ≤ Q.sub from
    fun e => ne (Lat.eq_of_le_mass e (by omega)))
  obtain ⟨w,hw,hw'⟩ := SetLike.not_le_iff_exists.mp (show ¬ Q.sub ≤ P.sub from
    fun e => ne.symm (Lat.eq_of_le_mass e (by omega)))
  have sup : P ⊔ Q = L :=
    le_antisymm (sup_le (show P ≤ L from h.le) (show Q ≤ L from h'.le))
      (gem h _ (show P ≤ P ⊔ Q from le_sup_left) (h'.le hw) hw'
        ((show Q.sub ≤ (P ⊔ Q).sub from (show Q ≤ P ⊔ Q from le_sup_right)) hw))
  have hm := Lat.mass_modular P Q
  rw [sup] at hm
  have d : Lat.Down 1 P (P ⊓ Q) := down_one inf_le_left (by omega)
  refine ⟨d, down_one inf_le_right (by omega), v,hv,w,hw, ?_, h.le hv, h'.le hw, ?_⟩
  · exact Lat.down_iff.mpr ⟨le_trans inf_le_left (show P ≤ L from h.le),
      le_inf h.shrink_le h'.shrink_le, by omega⟩
  · intro N hN vn wn
    refine gem h N (gem d N hN hv ?_ vn) (h'.le hw) hw' wn
    rw [Lat.sub_inf]
    exact fun e => hv' e.2

variable {k : Type} [CommRing k] [ZeroCast k p] [Algebra k K]
  (I : Interval (k := k) K) [PerfectRing I.A p]

abbrev Interval.start : K →+* I.A := I.ofK.hom.toRingHom
abbrev Interval.stop (t : K) : I.A →+* K := (I.atK t).hom.toRingHom

omit [ZeroCast k p] [PerfectRing I.A p] in
lemma ibase (t) : (I.stop t).comp I.start = RingHom.id K :=
  congrArg (fun f => CommAlgCat.Hom.hom f |>.toRingHom) (I.base t)

lemma ibase_lat (t) (L : Lat p n K) : (L.map I.start).map (I.stop t) = L := by
  rw [← Lat.map_comp, ibase, Lat.map_id]

omit [ZeroCast K p] [PerfectRing K p] [ZeroCast k p] [PerfectRing I.A p] in
private lemma ivec (t) (v : Lat.Vec p n K) : Lat.mapVec (I.stop t) (Lat.mapVec I.start v) = v := by
  funext i
  change ((Ghost.map (I.stop t)).comp (Ghost.map I.start)) (v i) = v i
  rw [← Ghost.map_comp, ibase, Ghost.map_id]
  rfl

private lemma arch_leg (h : Bow L M v w) (d : Lat.Down 1 P M) (hv : v ∈ P.sub) :
    ∃ N, Lat.Down 1 (L.map I.start) N ∧ Lat.Down 1 N (M.map I.start) ∧
      N.map (I.stop 0) = P ∧
      ∀ t, v + Te t • w ∈ (N.map (I.stop t)).sub ∧ Lat.Down 1 (N.map (I.stop t)) M := by
  obtain ⟨N,hN,dN,z⟩ := ((h.map I.start).add (Te I.t)).mid
  have dm (t) := Lat.Down.map dN (I.stop t)
  simp_rw [ibase_lat] at dm
  have zm (t) : v + Te t • w ∈ (N.map (I.stop t)).sub := by
    rw [Lat.map_sub]
    apply Submodule.subset_span
    refine ⟨_, z, ?_⟩
    have : (I.atK t).hom I.t = t := I.value t
    rw [map_add, LinearMap.map_smulₛₗ, ivec, ivec]
    simp [this]
  exact ⟨N,hN,dN,mid_eq (dm 0) d h.left_not (by simpa using zm 0) hv, fun t => ⟨zm t,dm t⟩⟩

lemma arch (h : Bow L M v w) (a : Lat.Down 1 P M) (b : Lat.Down 1 Q M)
    (hv : v ∈ P.sub) (hw : w ∈ Q.sub) :
    ∃ N R, Lat.Down 1 (L.map I.start) N ∧ Lat.Down 1 N (M.map I.start) ∧
      Lat.Down 1 (L.map I.start) R ∧ Lat.Down 1 R (M.map I.start) ∧
      N.map (I.stop 0) = P ∧ R.map (I.stop 0) = Q ∧
      ∀ t, t ≠ 0 → N.map (I.stop t) = R.map (I.stop t⁻¹) := by
  obtain ⟨N,hN,dN,eN,zN⟩ := arch_leg I h a hv
  obtain ⟨R,hR,dR,eR,zR⟩ := arch_leg I h.swap b hw
  refine ⟨N,R,hN,dN,hR,dR,eN,eR,fun t ht => ?_⟩
  refine mid_eq (zN t).2 (zR t⁻¹).2 (h.add (Te t)).left_not (zN t).1 ?_
  have := (R.map (I.stop t⁻¹)).sub.smul_mem (Te t) (zR t⁻¹).1
  rwa [smul_add, ← mul_smul, ← map_mul, mul_inv_cancel₀ ht,
    map_one, one_smul, add_comm] at this

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
