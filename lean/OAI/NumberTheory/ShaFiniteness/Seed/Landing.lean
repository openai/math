module

public import OAI.NumberTheory.ShaFiniteness.Seed.Prescribe
public import OAI.NumberTheory.ShaFiniteness.Seed.Clusters
public import OAI.NumberTheory.ShaFiniteness.Section.Split
import OAI.NumberTheory.ShaFiniteness.Pad.Grid
import OAI.NumberTheory.RankCircuits.EC.Parameter
import OAI.NumberTheory.ShaFiniteness.Pad.Transport
import OAI.NumberTheory.ShaFiniteness.Section.Perturb
import OAI.NumberTheory.ShaFiniteness.Section.Balance
import OAI.NumberTheory.ShaFiniteness.Section.Monomials

/-!
# Forcing split zeros near marked points
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

variable {ι : Type*} {E : Geo} {p : Nat.Primes} {e : Pad p} {K : Amb}
  {A : Pad p → ι → Pt} {k J : ℕ} {f : Pt → ℂ}

/-- Splitting indexed by a finite set of roots themselves. -/
abbrev AllRoots (E : Geo) (J : ℕ) (f : Pt → ℂ) (Z : Finset Pt) :=
  SplitS E 1 J f (fun P : Z => (P:Pt))

lemma AllRoots.card {Z : Finset Pt} (h : AllRoots E J f Z) : Z.card = J := by
  simpa using SplitS.card h

lemma AllRoots.zero_iff {Z : Finset Pt} (h : AllRoots E J f Z) (P : Pt) :
    f P = 0 ↔ P ∈ Z := by simpa using h.eq_zero P

private lemma exists_allRoots [Fintype ι] {R : ι → Pt} (h : SplitS E 1 J f R) :
    ∃ Z, AllRoots E J f Z := by
  classical
  refine ⟨Finset.univ.image R, h.mem, h.ne, ?_, Subtype.val_injective, ?_⟩
  · rw [Fintype.card_coe, Finset.card_image_of_injective _ h.inj,
      Finset.card_univ, h.card]
  · rintro ⟨P,hP⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hP
    exact h.zero i

/-- Properties of landing near the marks. -/
structure Landed (E : Geo) (K : Amb) (A : Pad p → ι → Pt) (k J : ℕ)
    (e : Pad p) (f : Pt → ℂ) : Prop where
  all_roots : ∃ Z, AllRoots E J f Z
  defined : ∀ P, f P = 0 → P ∈ Defined E (K ⊔ padQ e)
  marks : ∀ i, ∃ B : Finset Pt, B.card = k ∧ ∀ P ∈ B, f P = 0 ∧ dst E e P (A e i) ≤ rad p

lemma Landed.transport (h : Landed E K A k J e f)
    (hA : Marks E K A) (hf : OnField E K f)
    {d : Pad p} {g : AutC} (hg : Fixes g K) (hi : PadIso e d g) :
    Landed E K A k J d f := by
  classical
  refine ⟨h.all_roots, fun P hp => ?_, fun i => ?_⟩
  · obtain ⟨P,rfl⟩ := (E.auto g).surjective P
    rw [← hi.map_local hg]
    rw [hf g hg, map_eq_zero_iff _ g.injective] at hp
    exact (auto_mem_defined_map g).mpr (h.defined P hp)
  · obtain ⟨B,hc,hB⟩ := h.marks i
    refine ⟨B.image (E.auto g), (Finset.card_image_of_injective _ (E.auto g).injective).trans hc,
      fun P hp => ?_⟩
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hp
    rw [hf g hg, map_eq_zero_iff _ g.injective, hA.dst_auto hg hi]
    exact hB Q hQ

/-- Construct the template with no norm distortion in its factorization. -/
private lemma template {Z : Finset Pt}
    (hp : E.Good p) {D : ℕ} (hd : (World.fin e).v (D : ℂ) = 1)
    (hg : grid D ≤ Defined E K)
    (hZ : ∀ P ∈ Z, P ∈ Defined E K)
    (hc : Z.card = J) (hs : (∑ P ∈ Z, P) = 0) (hJ : J < D^2) :
    ∃ t ∈ Sects E 1 J, OnField E K t ∧
      ∀ P, feeS E 1 J (.fin e) t P = ∏ R ∈ Z, dst E e P R := by
  let r (i : Z) := (i:Pt)
  obtain ⟨Q,hQ,hfar⟩ := grid_far hp hd r (by simpa [hc])
  have hgreen : green E (.fin e) Q = 1 := by
    by_cases h : Q = 0
    · simp [h]
    rw [green_of_ne _ _ h, E.delta_good e hp, E.rho_grid_unit _ hd hQ h]
  have hne (i) : r i ≠ Q := by
    rintro eq
    simpa [eq] using hfar i
  have hsum : ∑ i, r i = 0 := (Finset.sum_attach Z (fun P => P)).trans hs
  obtain ⟨t,ht,htQ⟩ := SplitS.exists_normalized E 1 J r (by simpa)
    Subtype.val_injective hsum Q hne
  refine ⟨t,ht.mem,?_,?_⟩
  · apply covariant_iff_conj.mpr
    intro g hgK
    refine ht.unique (Sects.conj ht.mem g) ?_ (P := Q) (by simp [htQ]) ?_
    · intro i
      rw [conjFn, hZ (r i) i.property _ hgK.inv, ht.zero, map_zero]
    · rw [conjFn, hg hQ _ hgK.inv, htQ,map_one]
  · obtain ⟨c,-,he⟩ := ht.factor (.fin e)
    simp_rw [E.delta_good e hp] at he
    have hc' : c = 1 := by simpa [feeS,htQ,hgreen,hfar] using (he Q).symm
    intro P
    rw [he,hc',one_mul]
    exact Finset.prod_attach Z (dst E e P)

private lemma land_of_probe [NumberField K] {Z : Finset Pt}
    (hf : f ∈ Sects E 1 J) (hcov : OnField E K f)
    (hZ : Clusters E e (K ⊔ padQ e) (A e) k Z) (hc : Z.card = J) (hJ : 0 < J)
    (probe : ∀ R ∈ Z, ∃ Q, dst E e Q R ≤ rad p ∧
      feeS E 1 J (.fin e) f R < feeS E 1 J (.fin e) f Q) :
    Landed E K A k J e f := by
  classical
  have : Nonempty Z := Fintype.card_pos_iff.mp (by rwa [Fintype.card_coe,hc])
  obtain ⟨S,hS,hnear,huniq⟩ := Sects.split_near hf (w := .fin e)
    (fun i : Z => (i:Pt)) (by simpa) (rad_lt p)
    (fun i j ne => hZ.sep _ i.property _ j.property (fun eq => ne (Subtype.ext eq)))
    (fun i => probe _ i.property)
  refine ⟨exists_allRoots hS, ?_, ?_⟩
  · -- Conjugating over the local field doesn't change the matching.
    intro P hP g hg
    obtain ⟨i,rfl⟩ := (hS.eq_zero P).mp hP
    apply huniq i
    · rw [hcov _ (hg.mono le_sup_left),hP,map_zero]
    have hd := hZ.defined _ i.property
    rw [show E.auto g (S i) - i = E.auto g (S i - i) by rw [map_sub, hd g hg]]
    rw [rho_fin_transport (w := .fin e)]
    · exact hnear i
    apply (hg.mono le_sup_right).pad_norm
    have hs : S i ∈ Algebraic E := hS.algebraic (hcov.mono (le_alg K)) i
    have hl : K ⊔ padQ e ≤ padAlg e :=
      sup_le ((le_alg K).trans (alg_le_padAlg e)) (padQ_le e)
    exact (mem_defined.mp ((Defined E (padAlg e)).sub_mem
      (Defined.mono (alg_le_padAlg e) hs) (Defined.mono hl hd))).1
  · intro j
    obtain ⟨B,hB,hc,hnearB⟩ := hZ.marks j
    let l : B → Z := fun i => ⟨i,hB i.property⟩
    have li : Function.Injective l := fun _ _ he =>
      Subtype.ext (congrArg (fun z : Z => z.val) he)
    refine ⟨Finset.univ.image (S ∘ l), ?_, fun P hP => ?_⟩
    · rw [Finset.card_image_of_injective _ (hS.inj.comp li),
        Finset.card_univ, Fintype.card_coe, hc]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hP
    exact ⟨hS.zero (l i), dst_le (hnear (l i)).le (hnearB _ i.property)⟩

lemma force_landing [NumberField K] [Fintype ι]
    (hp : E.Good p) (hA : Marks E K A) (hk : k ≤ p.val)
    {D : ℕ} (hd : ¬ p.val ∣ D) (hg : grid D ≤ Defined E K)
    (hsize : 2*J < D^2) (hJ : Fintype.card ι * k + 2 ≤ J)
    (H : ℝ) (e : Pad p) :
    CanForce E K J {b | Tight E K A k J H b} e (Landed E K A k J e) := by
  have hu := (World.v_nat_unit e D).mpr hd
  have hg' : grid D ≤ Defined E (K ⊔ padQ e) :=
    hg.trans (Defined.mono le_sup_left)
  obtain ⟨Z,hZ,hc,hs⟩ := exists_clusters hp le_sup_right (hA.defined e)
    (hA.sep e) hk hu hg' hsize hJ
  obtain ⟨t,ht,hcov,he⟩ := template hp hu hg' hZ.defined hc hs (by omega)
  refine ⟨t,ht,hcov,?_,fun f hf hfK hn => land_of_probe hf hfK hZ hc (by omega) ?_⟩
  · intro P
    rw [he]
    exact Finset.prod_le_one₀ (fun _ _ => dst_nonneg ..) (fun _ _ => dst_one ..)
  intro R hR
  have htR : feeS E 1 J (.fin e) t R = 0 := by
    rw [he]
    exact Finset.prod_eq_zero hR (dst_self ..)
  obtain ⟨Q,hQ,h⟩ := hZ.test hR
  have hQR := hQ.trans_le (rad_sq p).le
  refine ⟨Q,hQR,?_⟩
  rw [← he Q] at h
  have hpow : rad p ^ 3 < rad p ^ 2 := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos (rad_pos p) _) (rad_lt p)
  have small (P) (hP : dst E e P R ≤ rad p) :
      feeS E 1 J (.fin e) (f-t) P < feeS E 1 J (.fin e) t Q := by
    rcases h with h | ⟨⟨i,hi⟩,h⟩
    · exact (hn.uniform (fun b hb => Tight.toCheap hb) P).trans_lt (hpow.trans_le h)
    · have hk' := pow_pos (rad_pos p) k
      exact ((hn P hk'.le (fun b hb => Tight.disk hb e i P (dst_le hP hi))).trans_lt
        (mul_lt_mul_of_pos_right hpow hk')).trans_le h
  apply probe_of_approx _ (small R (by rw [dst_self]; exact (rad_pos p).le)) (small Q hQR)
  rw [htR]
  exact (feeS_nonneg ..).trans_lt (small Q hQR)

end Seed
end OAI.NumberTheory.ShaFiniteness
