module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Stamp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Archimedean lattice: commensurability. -/

variable {K : Type} [Field K] [NumberField K]

def enter : Blank K →+ Scroll K :=
  (stamps K).subtype.prodMap (AddMonoidHom.id _)

lemma enter_sync : clean.Sync scrolls (enter (K := K)) := fun _ _ ↦ rfl

lemma enter_split :
    ∃ f : Scroll K →+ Blank K, ∃ d : ℕ, 0 < d ∧ ∀ b, f (enter b) = d • b := by
  let d := Nat.card (0 : D K).Ray
  have := (0 : D K).ray_finite le_rfl
  have atom (v : V K) : ∃ x : Token K, divAdd x = d • v.atom := by
    obtain ⟨x,_,e⟩ := (D.ray_zero (F := 0) (I := d • v.atom) (by simp [Away])).mp
      (by rw [map_nsmul]; exact card_nsmul_eq_zero')
    exact ⟨.ofMul x,e⟩
  choose x hx using atom
  let r := (Finsupp.linearCombination ℤ x).toAddMonoidHom
  have hr (J : D K) : divAdd (r J) = d • J := by
    induction J using D.induction with
    | zero => simp
    | add _ _ i j => rw [map_add,map_add,i,j,smul_add]
    | neg _ i => rw [map_neg,map_neg,i,smul_neg]
    | atom v => simpa [r,V.atom] using hx v
  let t : Scroll K →+ Blank K :=
    ((d • AddMonoidHom.id _ - r.comp divAdd).codRestrict (stamps K)
      (fun x ↦ show divAdd (d • x - r (divAdd x)) = 0 by rw [map_sub,map_nsmul,hr,sub_self])).prodMap
      (d • AddMonoidHom.id _)
  refine ⟨t,d,Nat.card_pos,fun b ↦ Prod.ext (Subtype.ext ?_) rfl⟩
  change d • b.1.val - r (divAdd b.1) = d • b.1.val
  rw [show divAdd b.1.val = 0 from b.1.2,map_zero,sub_zero]

namespace Dance

variable {G A B : Type*} [Group G] [Fintype G] [AddCommGroup A] [AddCommGroup B]
    (r : Dance G A) (s : Dance G B)

def average (f : A →+ B) : A →+ B where
  toFun x := ∑ g : G, s g (f (r g⁻¹ x))
  map_zero' := by simp
  map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]

lemma average_apply (f : A →+ B) (x : A) :
    r.average s f x = ∑ g, s g (f (r g⁻¹ x)) := rfl

lemma average_sync (f : A →+ B) : r.Sync s (r.average s f) := by
  intro g x
  rw [average_apply, ← Equiv.sum_comp (Equiv.mulLeft g), average_apply,map_sum]
  simp [r.mul,s.mul]

end Dance

lemma enter_return :
    ∃ f : Scroll K →+ Blank K, scrolls.Sync clean f ∧
    ∃ d : ℕ, 0 < d ∧ ∀ b, f (enter b) = d • b := by
  let := Fintype.ofFinite (Deck K)
  obtain ⟨r,d,h,e⟩ := enter_split (K := K)
  refine ⟨_, Dance.average_sync _ _ r, Fintype.card (Deck K) * d,
    Nat.mul_pos Fintype.card_pos h, fun b ↦ ?_⟩
  simp [Dance.average_apply,← enter_sync _ _, e,map_nsmul,mul_smul]

lemma etches :
    ∃ f : Scroll K →+ Face K, scrolls.Sync faces f ∧
    ∃ k : ℕ, 0 < k ∧
      (∀ x : Scroll K, divAdd x.1 = 0 → f x = 0 → k • x = 0) ∧
      ∀ w, ∃ x : Scroll K, divAdd x.1 = 0 ∧ f x = k • w := by
  obtain ⟨i,ih,inj⟩ := inscribe (K := K)
  obtain ⟨r,rh,d,pos,e⟩ := enter_return (K := K)
  have := blank_quot inj
  let n := Nat.card (Blank K ⧸ i.range)
  have hit (x) : n • r x ∈ i.range := by
    rw [← QuotientAddGroup.eq_zero_iff,QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero'
  choose f hf using hit
  let m : Scroll K →+ Face K :=
    ⟨⟨f,inj (by rw [hf,map_zero,smul_zero,map_zero])⟩, fun x y ↦ inj (by
      change i (f _) = i (f x + f y)
      rw [map_add,hf,hf,hf,map_add]
      exact nsmul_add ..)⟩
  refine ⟨m, fun g x ↦ inj ?_, n*d,Nat.mul_pos Nat.card_pos pos,?_,?_⟩
  · change i (f _) = i (faces g (f x))
    rw [ih,hf,hf,map_nsmul,rh]
  · intro x hx hm
    let b : Blank K := (⟨x.1,hx⟩,x.2)
    change (n*d) • enter b = _
    change f (enter b) = _ at hm
    rw [← map_nsmul,mul_smul,← e b,← hf, hm,map_zero,map_zero]
  · exact fun w ↦ ⟨enter (i w),(i w).1.2,inj (by
      change i (f _) = _
      rw [hf,e,map_nsmul,mul_smul])⟩

def etch : Scroll K →+ Face K := etches.choose

lemma etch_sync : scrolls.Sync faces (etch (K := K)) := etches.choose_spec.1

lemma etch_kill : ∃ k : ℕ, 0 < k ∧
    ∀ x : Scroll K, divAdd x.1 = 0 → etch x = 0 → k • x = 0 :=
  let ⟨k,n,h,_⟩ := (etches (K := K)).choose_spec.2; ⟨k,n,h⟩

lemma etch_hit : ∃ k : ℕ, 0 < k ∧
    ∀ w, ∃ x : Scroll K, divAdd x.1 = 0 ∧ etch x = k • w :=
  let ⟨k,n,_,h⟩ := (etches (K := K)).choose_spec.2; ⟨k,n,h⟩
