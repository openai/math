module

public import OAI.NumberTheory.Langlands.BZ.Parabolic
public import OAI.NumberTheory.Langlands.SmRep.InductionBasic
public import OAI.NumberTheory.Langlands.SmRep.ExactOp
public import OAI.NumberTheory.Langlands.SmRep.FG
import OAI.NumberTheory.Langlands.ProductMap
import OAI.NumberTheory.Langlands.JacquetBasic
import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.SmRep.InductionExact
import OAI.NumberTheory.Langlands.SmRep.PullMore
import OAI.NumberTheory.Langlands.SmRep.OuterAdmissible
import OAI.NumberTheory.Langlands.SmRep.Tensor
import OAI.NumberTheory.Langlands.MGL.Cat
import OAI.NumberTheory.Langlands.SmRep.Twist

/-!
# Adjunction, admissibility and exactness of induction; unit cases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open Filter _root_.Topology
open Langlands.MGL

variable {K : Type} [NontriviallyNormedField K] {a b n : ℕ}
variable (h : a + b = n)

local notation "P" => Blocks.parabolic (Blocks.bin a b h) K
local notation "M" => MGL a K × MGL b K

lemma surjective_projHom : Function.Surjective (projHom (K := K) a b h) :=
  fun m => ⟨⟨_, block₂_mem_parabolic h m⟩, proj₂_block₂ h m⟩

lemma isOpenMap_projHom : IsOpenMap (projHom (K := K) a b h) := by
  let q := projHom (K := K) a b h
  let j (m : M) : P := ⟨_, block₂_mem_parabolic h m⟩
  have hj : Continuous j := (continuous_block₂ h).subtype_mk _
  have hj₁ : j 1 = 1 := Subtype.ext (map_one (block₂ _ _ h))
  have hjq (m : M) : q (j m) = m := proj₂_block₂ h m
  change IsOpenMap q
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p, hp, rfl⟩
  let f (m : M) := p * j ((q p)⁻¹ * m)
  have hf : Continuous f := continuous_const.mul (hj.comp (continuous_const.mul continuous_id))
  have hm : f (q p) ∈ S := by simpa [f, hj₁] using hp
  exact mem_of_superset ((hS.preimage hf).mem_nhds hm)
    (fun m hm => ⟨f m, hm, by simp [f, hjq]⟩)

variable [LocalFld K]

lemma isCocompact_parabolic : SmRep.IsCocompact (P).subtypeₜ := by
  refine ⟨maxK n K, isCompact_maxK .., fun g => ?_⟩
  obtain ⟨p, k, rfl⟩ := (Blocks.bin a b h).iwasawa g
  exact ⟨p, k.val, k.property, rfl⟩

variable [IsUltrametricDist K]
variable {π : SmRep (MGL n K)} {σ : SmRep (MGL a K × MGL b K)}

lemma _root_.OAI.NumberTheory.Langlands.SmRep.Admissible.inflate (hs : σ.Admissible) :
    (inflate h σ).Admissible :=
  (hs.twist _).pull (isOpenMap_projHom h)

lemma _root_.OAI.NumberTheory.Langlands.SmRep.Admissible.bzInd (hs : σ.Admissible) :
    (ind _ _ h σ).Admissible :=
  (hs.inflate h).ind (isCocompact_parabolic h)

lemma _root_.OAI.NumberTheory.Langlands.SmRep.Admissible.prodAt {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
    (hp : π.Admissible) (ht : τ.Admissible) :
    (prodAt h π τ).Admissible :=
  (hp.outer ht).bzInd h

lemma exactOp_inflate : SmRep.ExactOp (inflate (K := K) h) :=
  (SmRep.exactOp_pull _).comp (SmRep.exactOp_twist _)

lemma exactOp_ind : SmRep.ExactOp (ind (K := K) a b h) :=
  (SmRep.exactOp_ind (isClosedEmbedding_parabolic h)).comp (exactOp_inflate h)

lemma exactOp_prodAt_right (τ : SmRep (MGL b K)) :
    SmRep.ExactOp (fun π => prodAt h π τ) :=
  (exactOp_ind h).comp (SmRep.exactOp_outer_right _ τ)

lemma exactOp_prodAt_left (π : SmRep (MGL a K)) :
    SmRep.ExactOp (prodAt h π) :=
  (exactOp_ind h).comp (SmRep.exactOp_outer_left _ π)

lemma _root_.OAI.NumberTheory.Langlands.SmRep.IsSubquotient.prodAt {π π' : SmRep (MGL a K)} {τ τ' : SmRep (MGL b K)}
    (hp : π.IsSubquotient π') (ht : τ.IsSubquotient τ') :
    (prodAt h π τ).IsSubquotient (prodAt h π' τ') :=
  ((exactOp_prodAt_right h τ).subquotient hp).trans
    ((exactOp_prodAt_left h π').subquotient ht)

/-- Frobenius reciprocity: induction is right adjoint to Jacquet. -/
@[no_expose]
def frobenius :
    π.Hom (ind _ _ h σ) ≃ₗ[ℂ] (jacquet _ _ h π).Hom σ :=
  ((inflate h σ).indEquiv _ π).trans (jacquetHomEquiv a b h).symm

lemma frobenius_proj (f : π.Hom (ind _ _ h σ)) (v : π) :
    frobenius h f (jacquetProj _ _ h π v) = indEval h σ 1 (f v) :=
  jacquetHomEquiv_symm_proj a b h _ v

lemma indEval_frobenius_symm (f : (jacquet _ _ h π).Hom σ) (v : π) (g : MGL n K) :
    indEval h σ g ((frobenius h).symm f v) =
      f (jacquetProj _ _ h π (π.ρ g v)) := by
  have e := frobenius_proj h ((frobenius h).symm f) (π.ρ g v)
  rwa [LinearEquiv.apply_symm_apply, SmRep.Hom.comm, indEval_ρ, one_mul, eq_comm] at e

lemma fg_of_inflate (hs : (inflate h σ).FG) : σ.FG := by
  obtain ⟨S, hS, htop⟩ := hs
  change Set σ at S
  refine ⟨S, hS, top_unique ?_⟩
  let T : (inflate h σ).Sub :=
    ((σ.span S).twist deltaHalf).pull (projHom ..)
  have ht : (inflate h σ).span S ≤ T := SmRep.span_le.mpr (σ.subset_span (s := S))
  rw [htop] at ht
  exact ht

lemma _root_.OAI.NumberTheory.Langlands.SmRep.FG.jacquet (hp : π.FG) : (jacquet _ _ h π).FG := by
  obtain ⟨S, hS, he⟩ := isCocompact_parabolic (K := K) h
  have hp' : (π.pull (P).subtypeₜ).FG := hp.pull hS fun g => by
    obtain ⟨p, k, hk, rfl⟩ := he g
    exact ⟨p, k, hk, rfl⟩
  apply fg_of_inflate h
  apply hp'.of_surjective (f := jacquetHomEquiv a b h (.id _))
  intro x
  obtain ⟨y, hy⟩ := jacquetProj_surjective a b h π x
  exact ⟨y, (jacquetHomEquiv_apply _ _ _ _ _).trans hy⟩

/-! ## Degenerate cases: the rank-zero unit -/

private lemma edge (hs : Function.Surjective (block₂ (R := K) a b h))
    (hd : ∀ m : M, deltaHalf m = 1)
    (he : σ.IsIso (π.pull (blockHom a b h))) :
    (ind _ _ h σ).IsIso π ∧ (jacquet _ _ h π).IsIso σ := by
  let S := Blocks.bin a b h
  have hu (u : MGL n K) (hu : u ∈ S.unipotent K) : u = 1 := by
    obtain ⟨m, rfl⟩ := hs u
    have e := (mem_bin_unipotent_iff_proj₂ h ⟨_, block₂_mem_parabolic h m⟩).mp hu
    rw [proj₂_block₂] at e
    rw [e, map_one]
  let σ' := π.pull (blockHom a b h)
  constructor
  · apply (he.bzInd h).trans
    have eval (g) (v : ind _ _ h σ') :
        indEval h σ' g v = π.ρ g (indEval h σ' 1 v) := by
      obtain ⟨m, rfl⟩ := hs g
      have hh := indEval_block h σ' m 1 v
      rw [mul_one, hd, Units.val_one, one_smul] at hh
      exact hh
    let f : (ind _ _ h σ').Hom π :=
      ⟨indEval h σ' 1, fun g v => by rw [indEval_ρ, one_mul]; exact eval g v⟩
    refine ⟨f.ofBijective ⟨?_, indEval_surjective h σ' 1⟩⟩
    intro v w e
    change indEval h σ' 1 v = indEval h σ' 1 w at e
    exact ind_ext h σ' fun g => by rw [eval g v, eval g w, e]
  · suffices hj : (jacquet _ _ h π).IsIso σ' from hj.trans he.symm
    refine jacquet_isIso_of_isCoinv a b h LinearMap.id ?_ ?_
    · intro m x
      rw [hd, Units.val_one, one_smul]
      rfl
    · refine ⟨fun x => ⟨x, rfl⟩, ?_, fun q _ => ⟨q, fun _ => rfl⟩⟩
      rintro ⟨u, h0⟩ x
      change π.ρ u x = (1 : ℂ) • x
      rw [hu u h0, π.ρ_one, one_smul]

omit [LocalFld K] [IsUltrametricDist K] in
lemma block₂_zero_left (m : MGL 0 K × MGL n K) :
    block₂ _ _ (Nat.zero_add n) m = m.2 := by
  have h := Nat.zero_add n
  have hc (x : Fin 0 → K) (y : Fin n → K) : cat h x y = y := by
    apply cat_ext h
    · exact fun i => Fin.elim0 i
    · intro i
      rw [cat_right, show catR h i = i by ext; simp]
  apply ext_mulVec_cat h
  intro x y
  rw [block₂_mulVec_cat, hc, hc]

omit [LocalFld K] [IsUltrametricDist K] in
lemma block₂_zero_right (m : MGL n K × MGL 0 K) :
    block₂ _ _ (Nat.add_zero n) m = m.1 := by
  have h := Nat.add_zero n
  have hc (x : Fin n → K) (y : Fin 0 → K) : cat h x y = x := by
    apply cat_ext h
    · intro i
      rw [cat_left, show catL h i = i by ext; simp]
    · exact fun i => Fin.elim0 i
  apply ext_mulVec_cat h
  intro x y
  rw [block₂_mulVec_cat, hc, hc]

variable (π)

local notation "𝟭₀" => SmRep.trivial (MGL 0 K) ℂ

private lemma edge_left :
    (prodAt (Nat.zero_add n) 𝟭₀ π).IsIso π ∧
      (jacquet _ _ (Nat.zero_add n) π).IsIso ((𝟭₀).outer π) := by
  apply edge
  · exact fun g => ⟨(1, g), block₂_zero_left _⟩
  · rintro ⟨x, y⟩
    rw [show x = 1 from Subsingleton.elim ..]
    simp [deltaHalf_apply]
  · have hb : blockHom (K := K) _ _ (Nat.zero_add n) = .snd _ _ :=
      DFunLike.ext _ _ (block₂_zero_left (n := n))
    rw [hb]
    exact ⟨(π.pull _).tensorLid⟩

private lemma edge_right :
    (prodAt (Nat.add_zero n) π 𝟭₀).IsIso π ∧
      (jacquet _ _ (Nat.add_zero n) π).IsIso (π.outer 𝟭₀) := by
  apply edge
  · exact fun g => ⟨(g, 1), block₂_zero_right _⟩
  · rintro ⟨x, y⟩
    rw [show y = 1 from Subsingleton.elim ..]
    simp [deltaHalf_apply]
  · have hb : blockHom (K := K) _ _ (Nat.add_zero n) = .fst _ _ :=
      DFunLike.ext _ _ (block₂_zero_right (n := n))
    rw [hb]
    exact ⟨(π.pull _).tensorRid⟩

lemma prodAt_unit_left : (prodAt (Nat.zero_add n) 𝟭₀ π).IsIso π := (edge_left π).1

lemma prodAt_unit_right : (prodAt (Nat.add_zero n) π 𝟭₀).IsIso π := (edge_right π).1

lemma jacquet_zero_left : (jacquet _ _ (Nat.zero_add n) π).IsIso ((𝟭₀).outer π) :=
  (edge_left π).2

lemma jacquet_zero_right : (jacquet _ _ (Nat.add_zero n) π).IsIso (π.outer 𝟭₀) :=
  (edge_right π).2

end OAI.NumberTheory.Langlands.BZ
