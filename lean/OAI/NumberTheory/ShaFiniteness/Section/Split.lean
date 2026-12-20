module
public import OAI.NumberTheory.ShaFiniteness.Section.Basic

/-!
# Factorization in the canonical metric and prescribed zeros
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Function

variable {E : Geo} {m d : ℕ} {f g : Pt → ℂ}

private lemma zero_of_factor {ι : Type*} [Fintype ι] {R : ι → Pt} {c : ℝ} {w : World}
    (hc : 0 < c) (e : ∀ P, feeS E m d w f P = c * ∏ i, E.delta w (P - R i)) (P) :
    f P = 0 ↔ ∃ i, R i = P := by
  rw [← feeS_eq_zero E m d w, e]
  simp [hc.ne', Finset.prod_eq_zero_iff, sub_eq_zero, eq_comm (a := P)]

lemma Sects.factor (hf : f ∈ Sects E m d) (hne : f ≠ 0) (w : World) :
    ∃ R : Fin (m^2*d) → Pt, (∀ P, f P = 0 ↔ ∃ i, R i = P) ∧
      ∃ c > 0, ∀ P, feeS E m d w f P = c * ∏ i, E.delta w (P - R i) := by
  obtain ⟨n,R,c,hn,hc,h⟩ := E.cost_factor w (mem_Sects.mp hf)
    ((map_ne_zero_iff _ (raiseS_injective ..)).mpr hne)
  obtain rfl : n = m^2*d := by exact_mod_cast hn.symm
  have e (P) : feeS E m d w f P = c * ∏ i, E.delta w (P - R i) := by
    obtain ⟨x,rfl⟩ := pr_surjective P
    rw [feeS_pr,h]
  exact ⟨R,zero_of_factor hc e,c,hc,e⟩

lemma Sects.factor_one (hf : f ∈ Sects E 1 d) (hne : f ≠ 0) (w : World) :
    ∃ R : Fin d → Pt, (∀ P, f P = 0 ↔ ∃ i, R i = P) ∧
      ∃ c > 0, ∀ P, feeS E 1 d w f P = c * ∏ i, E.delta w (P - R i) := by
  have h := Sects.factor hf hne w
  rwa [one_pow,one_mul] at h

lemma Sects.finite_zeros (hf : f ∈ Sects E m d) (hne : f ≠ 0) :
    {P | f P = 0}.Finite := by
  obtain ⟨R,h,_⟩ := Sects.factor hf hne (.inf 1)
  exact (Set.finite_range R).subset fun P => (h P).mp

variable {ι : Type*} [Fintype ι]

/-- Distinct zeros accounting for full degree. -/
structure SplitS (E : Geo) (m d : ℕ) (f : Pt → ℂ) (R : ι → Pt) : Prop where
  mem : f ∈ Sects E m d
  ne : f ≠ 0
  card : Fintype.card ι = m^2*d
  inj : Injective R
  zero : ∀ i, f (R i) = 0

namespace SplitS

variable {R : ι → Pt}

lemma factor (h : SplitS E m d f R) (w : World) :
    ∃ c > 0, ∀ P, feeS E m d w f P = c * ∏ i, E.delta w (P - R i) := by
  obtain ⟨S,hS,c,hc,e⟩ := Sects.factor h.mem h.ne w
  choose k hk using fun i => (hS _).mp (h.zero i)
  have hb : Bijective k := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun i j eq => h.inj (by rw [← hk,← hk,eq]), by rw [h.card,Fintype.card_fin]⟩
  refine ⟨c,hc,fun P => ?_⟩
  rw [e, ← Equiv.prod_comp (Equiv.ofBijective k hb)]
  simp [hk]

lemma eq_zero (h : SplitS E m d f R) (P) :
    f P = 0 ↔ ∃ i, R i = P := by
  obtain ⟨c,hc,e⟩ := h.factor (.inf 1)
  exact zero_of_factor hc e P

lemma smul (h : SplitS E m d f R) {a : ℂ} (ha : a ≠ 0) :
    SplitS E m d (a • f) R where
  mem := Submodule.smul_mem _ _ h.mem
  ne := smul_ne_zero ha h.ne
  card := h.card
  inj := h.inj
  zero i := by simp [h.zero]

lemma unique (h : SplitS E m d f R) (hg : g ∈ Sects E m d)
    (hz : ∀ i, g (R i) = 0) {P} (hne : f P ≠ 0) (he : g P = f P) :
    g = f := by
  by_contra hc
  have hs : SplitS E m d (g-f) R :=
    ⟨Submodule.sub_mem _ hg h.mem,sub_ne_zero.mpr hc,h.card,h.inj,
      fun i => by simp [hz,h.zero]⟩
  exact hne ((h.eq_zero P).mpr ((hs.eq_zero P).mp (sub_eq_zero.mpr he)))

lemma proportional (h : SplitS E m d f R) (hg : g ∈ Sects E m d)
    (hz : ∀ i, g (R i) = 0) : ∃ a : ℂ, g = a • f := by
  rcases eq_or_ne g 0 with rfl|hne
  · exact ⟨0,by simp⟩
  obtain ⟨P,hP⟩ : ∃ P, g P ≠ 0 := Function.ne_iff.mp hne
  have hp : f P ≠ 0 := by
    rw [Ne, h.eq_zero]
    rintro ⟨i,rfl⟩
    exact hP (hz i)
  refine ⟨_, (h.smul (div_ne_zero hP hp)).unique hg hz (P := P) ?_ ?_⟩ <;> simp [hp,hP]

lemma exists_of_sum (E : Geo) (m d : ℕ) (R : ι → Pt)
    (hc : Fintype.card ι = m^2*d) (hsum : ∑ i, R i = 0) :
    ∃ f ∈ Sects E m d, f ≠ 0 ∧ ∀ P, f P = 0 ↔ ∃ i, R i = P := by
  let z i := -(R i).up
  have hz : pr 0 = pr (∑ i, z i) := by simp [z,map_sum,hsum]
  let F x := (∏ i, E.T.psi (z i) x) * phase (0 - ∑ i, z i) x ^ 2
  have hF : E.T.Sec (m^2*d : ℕ) 0 F :=
    ((Theta.Sec.prod (s := Finset.univ) (fun i _ => E.T.sec_psi (z i))).relabel hz).adjust
      (by simp [hc]) rfl
  have he (P) : lowerS E m d F P = 0 ↔ ∃ i, R i = P := by
    simp [lowerS_apply,F,z,div_eq_zero_iff,Finset.prod_eq_zero_iff,←sub_eq_add_neg,
      sub_eq_zero,eq_comm (a := P)]
  refine ⟨_,Sects_lowerS hF,?_,he⟩
  obtain ⟨P,hP⟩ := (Set.finite_range R).exists_notMem
  intro e
  exact hP ((he P).mp (by rw [e]; rfl))

lemma exists_split (E : Geo) (m d : ℕ) (R : ι → Pt)
    (hc : Fintype.card ι = m^2*d) (hinj : Injective R) (hsum : ∑ i, R i = 0) :
    ∃ f, SplitS E m d f R := by
  obtain ⟨f,hf,hne,he⟩ := exists_of_sum E m d R hc hsum
  exact ⟨f,hf,hne,hc,hinj,fun i => (he _).mpr ⟨i,rfl⟩⟩

lemma exists_normalized (E : Geo) (m d : ℕ) (R : ι → Pt)
    (hc : Fintype.card ι = m^2*d) (hinj : Injective R) (hsum : ∑ i, R i = 0)
    (P : Pt) (hp : ∀ i, R i ≠ P) :
    ∃ f, SplitS E m d f R ∧ f P = 1 := by
  obtain ⟨f,hf⟩ := exists_split E m d R hc hinj hsum
  have ne : f P ≠ 0 := (hf.eq_zero P).not.mpr (not_exists.mpr hp)
  exact ⟨_,hf.smul (inv_ne_zero ne),by simp [ne]⟩

end SplitS

end OAI.NumberTheory.ShaFiniteness
