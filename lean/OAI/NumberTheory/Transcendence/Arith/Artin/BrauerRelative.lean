module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerClifford

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Arith

variable {G : Type} [Group G] [TopologicalSpace G]
  {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  {M : Type*} [AddCommGroup M]

/-- Inflate an induction of a character. -/
lemma inflate [IsTopologicalGroup G] [CompactSpace G]
    (q : G →* Q) (qc : Continuous q) (hq : Function.Surjective q)
    (K : Subgroup Q) (χ : CFT.Char K)
    {H : Type} [Group H] [TopologicalSpace H]
    (f : H →* G) (fc : Continuous f) (fo : IsOpenMap f) (hf : f.range = K.comap q) :
    ∃ ψ : CFT.Char H,
      (∀ t (x : K), q (f t) = x → ψ t = χ x) ∧
      (ψ.toArtin.coind f fo).character = (χ.toArtin.pushSub.comp q qc).character := by
  have hu (t : H) : f t ∈ K.comap q := hf ▸ ⟨_,rfl⟩
  let a := (q.comp f).codRestrict K hu
  have ac : Continuous a := (qc.comp fc).subtype_mk _
  refine ⟨χ.comp a ac,fun t x e => congrArg χ (Subtype.ext e),
    χ.toArtin.character_inflation f K.subtype a q fc _ continuous_subtype_val _ ac
      (fun _ _ => isOpen_discrete _) _ (fun _ _ => isOpen_discrete _) ?_ hq rfl ?_⟩
  · intro x
    obtain ⟨g,he⟩ := hq x
    obtain ⟨t,rfl⟩ := show g ∈ f.range by rw [hf, Subgroup.mem_comap, he]; exact x.prop
    exact ⟨t,Subtype.ext he⟩
  · intro g hg
    have e : q g = 1 := hg
    obtain ⟨t,rfl⟩ := show g ∈ f.range by rw [hf, Subgroup.mem_comap, e]; exact K.one_mem
    exact ⟨t,Subtype.ext e,rfl⟩

variable [DiscreteTopology G] [Finite G]

def Test (N : Subgroup G) (d : Artin qbar G → M) : Prop :=
  ∀ (H : Subgroup G), Subgroup.center G ≤ H → ∀ χ : CFT.Char H,
    (∃ t : H, t.val ∈ N ∧ χ t ≠ 1) → d χ.toArtin.pushSub = 0

namespace Test

variable {N : Subgroup G} {d : Artin qbar G → M}
  (h : Test N d) (hd : IsAdditive d)
include h hd

lemma quotient (q : G →* Q) (hq : Function.Surjective q) :
    Test (N.map q) (fun V => d (V.pull q)) := by
  rintro K hK χ ⟨x,⟨g,hg,e⟩,hne⟩
  let H := K.comap q
  obtain ⟨ψ,hψ,he⟩ := inflate q continuous_of_discreteTopology hq K χ H.subtype
    continuous_subtype_val (fun _ _ => isOpen_discrete _) H.range_subtype
  have hg' : g ∈ H := by rw [show H = K.comap q from rfl, Subgroup.mem_comap, e]; exact x.prop
  refine (hd.congr he.symm).trans (h H ?_ ψ ⟨⟨g,hg'⟩,hg, (hψ ⟨g,hg'⟩ x e).symm ▸ hne⟩)
  intro z hz
  change q z ∈ K
  refine hK (Subgroup.mem_center_iff.mpr fun y => ?_)
  obtain ⟨y,rfl⟩ := hq y
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz]

lemma push (f : Q →* G) (hi : Function.Injective f)
    (hz : Subgroup.center G ≤ f.range)
    (χ : CFT.Char Q) (x : Q) (hx : f x ∈ N) (hne : χ x ≠ 1) :
    d (χ.toArtin.push f) = 0 := by
  let e := MonoidHom.ofInjective hi
  let u := e.symm.toMonoidHom
  have hu (y) : f (u y) = f.range.subtype y :=
    congrArg Subtype.val (e.apply_symm_apply y)
  let ψ := χ.comp u continuous_of_discreteTopology
  refine (hd.congr (χ.toArtin.character_through u f f.range.subtype hu e.symm.surjective).symm).trans
    (h f.range hz ψ ⟨e x,hx,?_⟩)
  change χ (e.symm (e x)) ≠ 1
  rwa [e.symm_apply_apply]


lemma subgroup (H : Subgroup G) (hz : Subgroup.center G ≤ H) :
    Test (N.comap H.subtype) (fun V => d V.pushSub) := by
  rintro K hK χ ⟨x,hx,hne⟩
  refine (hd.congr (χ.toArtin.character_push_push K.subtype H.subtype)).trans
    (h.push hd (H.subtype.comp K.subtype) (H.subtype_injective.comp K.subtype_injective) ?_ χ x hx hne)
  intro g hg
  have : (⟨g,hz hg⟩ : H) ∈ K := hK (Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp hg y.val))
  exact ⟨⟨_,this⟩,rfl⟩

lemma line (A : Artin qbar G) (ha : A.dim = 1) (hk : ¬ N ≤ A.ρ.ker) : d A = 0 := by
  obtain ⟨χ,e⟩ := A.exists_toArtin ha
  rw [hd.congr e, ← hd.congr χ.toArtin.character_coind_id]
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ N, x ∉ A.ρ.ker := by
    by_contra! h
    exact hk h
  refine h.push hd (.id G) Function.injective_id (fun _ _ => ⟨_,rfl⟩) χ x hx ?_
  intro he
  exact hne (by rw [ker_congr e, ← acts_one, ← he]; exact χ.acts x)

end Test


omit [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q] in
lemma comm_le_map (f : G →* Q) (hf : Function.Surjective f)
    (N : Subgroup G) (hn : commutator G ≤ N) :
    commutator Q ≤ N.map f :=
  calc
    _ = (commutator G).map f := by
      rw [map_commutator_eq, f.range_eq_top_of_surjective hf]; rfl
    _ ≤ _ := Subgroup.map_mono hn

def Below (M : Type*) [AddCommGroup M] (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G],
    Nat.card G < n → ∀ N, commutator G ≤ N → ∀ d : Artin qbar G → M,
      IsAdditive d → Test N d → Supported N d

variable (ih : Below M (Nat.card G)) (N : Subgroup G) (hn : commutator G ≤ N)
  (d : Artin qbar G → M) (hd : IsAdditive d) (ht : Test N d)

include ih hn hd ht

private lemma faithful (A : Artin qbar G) (ha : A.Irred) (hk : ¬N ≤ A.ρ.ker)
    (hne : d A ≠ 0) :
    Function.Injective A.ρ := by
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra h
  let K := A.ρ.ker
  let q := QuotientGroup.mk' K
  have hq := QuotientGroup.mk'_surjective K
  let B := A.quotient K le_rfl
  have e : B.pull q = A := quotient_comp ..
  have hn' : Nat.card (G ⧸ K) < Nat.card G := by
    simpa only [← K.card_eq_card_quotient_mul_card_subgroup] using
      lt_mul_of_one_lt_right (Nat.card_pos (α := G ⧸ K)) (K.one_lt_card_iff_ne_bot.mpr h)
  rw [← e] at ha hk hne
  exact hne (ih _ hn' _ (comm_le_map q hq N hn) _
    (hd.compPull q) (ht.quotient hd q hq) B ((irred_pull B q hq).mp ha)
    (fun h => hk (Subgroup.map_le_iff_le_comap.mp h)))


private lemma loc [N.Normal] : LocalSupport (QuotientGroup.mk' N) d := by
  intro H hz hne
  have hn' : Nat.card H < Nat.card G := by
    have := QuotientGroup.nontrivial_iff.mpr hne
    simpa only [← H.card_eq_card_quotient_mul_card_subgroup] using
      lt_mul_of_one_lt_left (Nat.card_pos (α := H)) (Finite.one_lt_card (α := G ⧸ H))
  change Supported ((QuotientGroup.mk' N).ker.comap H.subtype) _
  rw [QuotientGroup.ker_mk']
  refine ih _ hn' _ ?_ _ (hd.compPush H.subtype) (ht.subgroup hd H hz)
  rw [← Subgroup.map_le_iff_le_comap, map_commutator_eq]
  exact (Subgroup.commutator_mono le_top le_top).trans hn


private lemma step : Supported N d := by
  intro A ha hk
  by_contra hne
  have hf := faithful ih N hn d hd ht A ha hk hne
  have hz : Subgroup.center G ≠ ⊤ := by
    intro h
    have := Subgroup.center_eq_top_iff.mp h
    exact hne (ht.line hd A ha.dim_of_comm hk)
  have := Subgroup.Normal.of_commutator_le G hn
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hn
  have hl := loc ih N hn d hd ht
  let q := QuotientGroup.mk' N
  have hk' : ¬q.ker ≤ A.ρ.ker := by rwa [QuotientGroup.ker_mk']
  have hp : A.Primitive := fun H hH W e => by
    by_contra hc; exact hne (hl.zero_of_induced hd ha hk' H hH hc W e)
  have hc := hp.centrality A ha hf
  have hn' := hc.not_nil hz
  have hg : Glues q := by
    refine hc.glues hz (QuotientGroup.mk'_surjective N) ?_
    let C := Subgroup.center G ⊓ q.ker
    let f := QuotientGroup.mk' C
    have hs := (hl.mono f ((QuotientGroup.ker_mk' C).le.trans inf_le_right)).of_central
      hd hn' (QuotientGroup.mk'_surjective C)
      ((QuotientGroup.ker_mk' C).le.trans inf_le_left)
    have le : f.ker ≤ A.ρ.ker := by
      by_contra e; exact hne (hs A ha e)
    rw [QuotientGroup.ker_mk', (MonoidHom.ker_eq_bot_iff _).mpr hf] at le
    exact bot_unique le
  exact hne (hl.of_glues hd hn' hg A ha hk')


omit ih

theorem relative : Supported N d := by
  suffices ∀ n, Below M n from this _ _ (Nat.lt_succ_self _) _ hn _ hd ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ _ hlt
    exact fun N hn d hd ht => step (ih _ hlt) N hn d hd ht

end Artin.Brauer

end OAI.NumberTheory.Transcendence
