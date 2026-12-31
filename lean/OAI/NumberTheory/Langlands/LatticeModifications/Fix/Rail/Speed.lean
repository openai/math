module

import OAI.NumberTheory.Langlands.LatticeModifications.Fix.ClockWeights
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail.RowTicket
public import OAI.NumberTheory.Langlands.LatticeModifications.ChainTempo.Tempo
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixFrob
public import OAI.NumberTheory.Langlands.AG.Chern

/-! # Change of speed under Frobenius

Use homogeneity for the coefficient scaling of both matrix entries and Euler prices.
Then moving the row expansion computes the new matrix.
-/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {K : Type 1} [Field K]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  {u v w : List (Step n E)}

open Corr

namespace Rail


variable (H : Rail p k n E K)
  {d : ℤ} {σ : Equiv.Perm E} {τ : K ≃+* K}

omit [Finite E] in
lemma eu_rename (σ : Equiv.Perm E) (a : Idxs u) :
    reindex σ.symm (eu (Idxs.rename σ u a)) = eu a := by
  change (reindex σ.symm).toRingHom (total _ _) = total _ _
  rw [map_total,total_rename]
  congr 1
  funext e i
  change reindex σ.symm (z ℚ (σ e) i) = _
  rw [reindex_z,σ.symm_apply_apply]

def Moves (d : ℤ) (σ : Equiv.Perm E) (τ : K ≃+* K) : Prop :=
  ∀ x, H.φ (A.pull (clock p k n d σ) x) = τ (H.φ x)

lemma moves (d : ℤ) (σ : Equiv.Perm E) : ∃ τ, H.Moves d σ τ := by
  let f := clock p k n d σ
  exact H.extend {
    __ := (A.pull f).toRingHom
    invFun := A.pull (inv f)
    left_inv x := by
      change A.pull _ (A.pull f _) = _
      rw [← A.pull_comp,IsIso.inv_hom_id,A.pull_id]
    right_inv x := by
      change A.pull f (A.pull _ _) = _
      rw [← A.pull_comp,IsIso.hom_inv_id,A.pull_id]
  }

include H in
lemma charZero : CharZero K :=
  ⟨fun i j e => Nat.cast_injective (R := Frac n E ℚ) (H.ι.injective
    (by rwa [map_natCast,map_natCast]))⟩

include H in
lemma prime_ne : (p : K) ≠ 0 :=
  letI := H.charZero
  Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero

variable [ChernAPI k]

lemma move_z (t : H.Moves d σ τ) (e : E) (i : Fin n) :
    τ (H.ι (z ℚ e i)) = (p : K) ^ d * H.ι (z ℚ (σ.symm e) i) := by
  have := H.charZero
  rw [← H.chern_image,← t,clock_line,map_rat_smul,H.chern_image,Rat.smul_def]
  rw [Rat.cast_zpow,Rat.cast_natCast]

lemma move_form (t : H.Moves d σ τ) {m} {c : Coord n E ℚ} (hc : Op.Form m c) :
    τ (H.ι (algebraMap _ _ c)) =
    (p : K) ^ (d * m) * H.ι (reindex σ.symm (algebraMap _ _ c)) := by
  induction hc with
  | zero => simp
  | scalar x =>
    rw [← coeff_eq,reindex_scalar,eq_ratCast,map_ratCast,map_ratCast,mul_zero,zpow_zero,one_mul]
  | add _ _ a b => simp only [map_add,a,b,mul_add]
  | step j _ ih =>
    simp only [map_mul,ih]
    rcases j with ⟨e,i⟩
    rw [← z,H.move_z t,reindex_z,mul_add,mul_one,zpow_add₀ H.prime_ne]
    ac_rfl


lemma move_homogeneous (t : H.Moves d σ τ) {m} {x} (hx : Op.HasDegree x m)
    {r} (e : H.ι r = H.φ x) :
    τ (H.ι r) = (p : K) ^ (d * m) * H.ι (reindex σ.symm r) := by
  obtain ⟨c,hc,rfl⟩ := H.form _ _ hx
  rw [H.coeff] at e
  rw [H.ι.injective e]
  exact H.move_form t hc

variable [CorrMatrix p k n E] [H.Pulse] [ChainOrientationLaws p k n E]

lemma move_loc (t : H.Moves d σ τ)
    {α : Corr p k (u.map (Step.map σ)) (v.map (Step.map σ))}
    {i} (ha : α.HasDegree i) (a : Idxs u) (b : Idxs (v.map (Step.map σ))) :
    τ (H.ι (loc α b (Idxs.rename σ u a)) * H.price (Idxs.rename σ u a)) =
      (p : K) ^ (d * (i + wordDim v)) *
        (H.ι (reindex σ.symm (loc α b (Idxs.rename σ u a))) * H.price a) := by
  have e := Pulse.beat (H := H) ha.fin (Idxs.rename σ u a) b
  rw [price,← map_mul] at e
  have m := H.move_homogeneous t
    (probe_degree _ _ _ _ ((rel_degree ha).base _)) e
  rw [map_mul,map_mul,map_mul,eu_rename,wordDim_map,wordDim_map] at m
  rw [price,map_mul,m,map_mul]
  rw [show -(wordDim u : ℤ) + i + (wordDim u + wordDim v) = i + wordDim v by omega]


variable [ProperCancel (Space k)] [PairProper p k n E]

lemma move_price (t : H.Moves d σ τ) (a : Idxs u) :
    τ (H.price (Idxs.rename σ u a)) =
      (p : K) ^ (d * (wordDim u : ℤ)) * H.price a := by
  simpa [H.identity] using H.move_loc t id_degree a (Idxs.rename σ u a)

lemma move_code (t : H.Moves d σ τ)
    {α : Corr p k (u.map (Step.map σ)) (v.map (Step.map σ))}
    {i} (ha : α.HasDegree i) (a : Idxs u) (b : Idxs v) :
    τ (H.code α (Idxs.rename σ u a) (Idxs.rename σ v b)) =
      H.ι ((p : Frac n E ℚ) ^ (d * i) *
        reindex σ.symm (loc α (Idxs.rename σ v b) (Idxs.rename σ u a))) /
        H.price b * H.price a := by
  rw [code,rates,div_mul_eq_mul_div,map_div₀,H.move_loc t ha,H.move_price t,
    mul_add,zpow_add₀ H.prime_ne,mul_comm ((p : K) ^ (d*i)),mul_assoc,
    mul_div_mul_left _ _ (zpow_ne_zero _ H.prime_ne),
    map_mul,map_zpow₀,map_natCast,← mul_assoc,div_mul_eq_mul_div]


include H in
public lemma matrixFrob : CorrMatrixFrob p k n E where
  loc_baseF d σ {u v α i} ha a b := by
    obtain ⟨τ,t⟩ := H.moves d σ
    have f := H.row ha.fin (Idxs.rename σ u a)
    have g := f.move _ _ t
    rw [← seat_clock] at g
    have r := pair.isPullback_F p k d σ u v
    choose z top bot using fun j => r.exists_lift _ _ (g.over j)
    have m := g.base r bot top
    apply H.loc_of_code
    rw [H.read_code (baseF_degree d σ ha).fin m
        (fun j => (Idxs.rename σ v).symm j.val),
      ← H.move_code t ha,
      H.read_code ha.fin f (fun j => j.val) (fun _ => rfl) (Idxs.rename σ v b),map_sum]
    · simp [Equiv.eq_symm_apply, apply_ite τ]
    · intro j
      rw [← cancel_mono (chain.F p k d σ v),seat_clock,
        Equiv.apply_symm_apply,Category.assoc,← pair.F_snd,← Category.assoc,top]
      rfl

omit [CorrMatrix p k n E] [H.Pulse] [ChernAPI k] in
lemma speed {i} {x : Op (chain.src p k u)} (hx : x.HasDegree i)
    {J : Type} [Fintype J] (e : Idxs u ≃ J) {c : J → K}
    (t : Op.Ticket H.φ x (input ..) (fun j => fixedChain p k (e.symm j)) c)
    (r : ℚ) (hr : ∀ a, c (e a) = (r : K) * (H.price a)⁻¹) :
    x = r • chain.orient p k u := by
  let g := graphMap (𝟙 (chain p k u)) (Category.id_comp _)
  have ps := (chain.src_proper p k u).rep
  have pf := pair.fst_proper p k u u
  have pg := pf.rep.sec (show g ≫ pair.fst .. = 𝟙 _ from rfl)
  have P := pf.rep.comp ps
  have hp : g ≫ pair.fst .. ≫ chain.src .. = chain.src .. := rfl
  have h : Function.LeftInverse (Op.postₗ (pair.fst p k u u) (by rfl))
      (Op.postₗ g hp) := by
    intro y
    rw [Op.postₗ_apply,Op.postₗ_apply,Op.post_post _ pg pf ps _ _ (by rfl)]
    exact y.post_id ps
  let B := pb.isPullback (pair.fst p k u u ≫ chain.src ..) (input ..)
  apply h.injective
  apply H.detect P B
  have ys := (chain.orient_strong p k u).degree
  rw [map_smul,map_smul]
  apply (H.gallery ..).ext H.inj ((hx.post hp).base B).fin
    (Submodule.smul_mem _ _ ((ys.post hp).base B).fin)
  intro j
  apply H.inj
  obtain ⟨s,se,w,wy⟩ := ((H.fundamental u).post pg P hp).chart B
  have wx := (t.post pg P hp).expansion B (e := fun i => se (e.symm i)) (fun i => w (e.symm i))
  let l := H.φ.toAddMonoidHom.comp
    (probe p k j.val.1 j.val.2).toAddMonoidHom
  have hl a b : l (Op.scale a b) = H.φ a * l b := by
    change H.φ (probe _ _ _ _ _) = _
    rw [probe_scale,map_mul]
    rfl
  have := H.charZero
  change l _ = l (r • _)
  rw [wx l hl,map_rat_smul,Rat.smul_def,wy l hl,← Equiv.sum_comp e,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hr,mul_assoc,Op.point_congr (congrArg s (e.symm_apply_apply a)) (et := se a)]


include H in
public lemma chainTempo : ChainTempo p k n E where
  orient_F d σ u s := by
    obtain ⟨τ,t⟩ := H.moves d σ
    have m := (H.fundamental (u.map (Step.map σ))).move _ _ t
    rw [← input_clock] at m
    refine H.speed ((chain.orient_strong ..).degree.base s) (Idxs.rename σ u)
      (m.base s (fun _ => fixedChain_src ..) (fun _ => by rw [seat_clock,Equiv.apply_symm_apply])) _ ?_
    have := H.charZero
    intro a
    rw [map_inv₀]
    change (τ (H.price _))⁻¹ = _
    rw [H.move_price t,mul_inv,Rat.cast_zpow,Rat.cast_natCast,neg_mul,zpow_neg]

end OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail
