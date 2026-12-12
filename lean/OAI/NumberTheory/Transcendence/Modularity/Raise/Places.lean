module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLStatement

/-!
# Definite-adèlic places and neat levels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace Raising

open JL GLq Filter
open scoped Topology

variable {p q r : Primes} {S : Finset Primes}

abbrev awayEmb (S : Finset Primes) : GLAd →* DAd S :=
  (MonoidHom.inl ..).comp (R.prAway K S)

def sg (_ : q ∉ S) : GLq q →* DAd S := (awayEmb S).comp (GLAd.single q)

def rg (h : q ∈ S) : Dq q →* DAd S := (MonoidHom.inr ..).comp (DR.single ⟨q, h⟩)

variable (h : q ∉ S)

lemma sg_fst (x) : (sg h x).1.val = GLAd.single q x := by
  change (R.prAway K S _).val = _
  apply RestrictedProduct.ext
  intro i
  rw [R.val_prAway, R.mask_apply]
  split
  · rfl
  · symm; exact R.single_ne _ (by rintro rfl; contradiction) x

lemma sg_snd (x) : (sg h x).2 = 1 := rfl

lemma split_sg (x) : DAd.split S q (sg h x) = x := by
  rw [DAd.split_apply, sg_fst, R.single_same]

lemma split_sg_of_ne (ne : r ≠ q) (x) : DAd.split S r (sg h x) = 1 := by
  rw [DAd.split_apply, sg_fst, R.single_ne _ ne]

lemma split_rg (k : r ∈ S) (x) : DAd.split S q (rg k x) = 1 := by rw [DAd.split_apply]; rfl

lemma adel_ext {g g' : DAd S} (e : ∀ r, DAd.split S r g = DAd.split S r g') (b : g.2 = g'.2) :
    g = g' := by
  simp only [DAd.split_apply] at e
  exact Prod.ext (Subtype.ext (RestrictedProduct.ext _ _ e)) b

lemma commute_sg {g} (e : DAd.split S q g = 1) (x) : Commute g (sg h x) := by
  refine adel_ext (fun i => ?_) (by simp [sg_snd])
  by_cases ne : i = q
  · subst i; rw [map_mul, map_mul, e, one_mul, mul_one]
  · rw [map_mul, map_mul, split_sg_of_ne _ ne, one_mul, mul_one]

lemma eventually_sg {s : Set (DAd S)} (hs : s ∈ 𝓝 1) :
    ∀ᶠ r in cofinite, ∀ k : r ∉ S, ∀ x ∈ K r, sg k x ∈ s := by
  have c : Continuous (awayEmb S) :=
    (R.continuous_prAway ..).prodMk continuous_const
  filter_upwards [R.eventually_single _ (c.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hs))]
    with r hr k x hx
  exact hr x hx

/-! ## Full K at q -/

structure Full (h : q ∉ S) (J : Subgroup (DAd S)) : Prop where
  co : J.IsCO
  proj {g} : g ∈ J → DAd.split S q g ∈ K q
  single {x} : x ∈ K q → sg h x ∈ J

def away (q : Primes) (J : Subgroup (DAd S)) :=
  J ⊓ (DAd.split S q).ker

def edge (q : Primes) (J : Subgroup (DAd S)) :=
  J ⊓ (I q).comap (DAd.split S q)

lemma away_edge (J : Subgroup (DAd S)) : away q J ≤ edge q J :=
  fun _ hg => ⟨hg.1, show DAd.split S q _ ∈ I q by rw [hg.2]; exact (I q).one_mem⟩

variable {h} {J H : Subgroup (DAd S)}

namespace Full

lemma edge_co (hf : Full h J) : (edge q J).IsCO :=
  hf.co.of_le (hf.co.isOpen.inter ((co_I q).isOpen.preimage (DAd.continuous_split ..))) inf_le_left

lemma sg_edge (hf : Full h J) {x} (hx : x ∈ I q) : sg h x ∈ edge q J :=
  ⟨hf.single (K0_le _ _ hx), show DAd.split S q _ ∈ I q by rwa [split_sg]⟩

lemma decompose (hf : Full h J) {g} (hg : g ∈ J) :
    ∃ y ∈ away q J, g = y * sg h (DAd.split S q g) :=
  ⟨_, ⟨J.mul_mem hg (J.inv_mem (hf.single (hf.proj hg))),
      show DAd.split S q _ = 1 by rw [map_mul, map_inv, split_sg, mul_inv_cancel]⟩,
    (inv_mul_cancel_right ..).symm⟩

private lemma core {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A H M : Subgroup G} (hf : H.IsCO) (le : A ≤ H) (ho : IsOpen (M : Set G)) :
    ∃ J : Subgroup G, J.IsCO ∧ J ≤ H ∧ A ≤ Subgroup.normalizer (J : Set G) ∧ J ≤ M ∧
      ∀ g ∈ H, (∀ a ∈ A, a * g * a⁻¹ ∈ M) → g ∈ J := by
  let J := H ⊓ ⨅ a ∈ A, M.comap ((MulAut.conj a).toMonoidHom)
  have mem g : g ∈ J ↔ g ∈ H ∧ ∀ a ∈ A, a * g * a⁻¹ ∈ M := by simp [J]
  have c : Continuous fun x : G × G => x.1 * x.2 * x.1⁻¹ := by fun_prop
  obtain ⟨u, v, -, hv, hu, h1, h⟩ := generalized_tube_lemma hf.isCompact
    (isCompact_singleton (x := (1 : G))) (ho.preimage c) (by
      rintro ⟨a, g⟩ ⟨_, rfl⟩; simp)
  have op : IsOpen (J : Set G) := J.isOpen_of_mem_nhds <| by
    filter_upwards [hf.nhds, hv.mem_nhds (h1 rfl)] with g hg gv
    exact (mem g).mpr ⟨hg, fun a ha => h (a := (a, g)) ⟨hu (le ha), gv⟩⟩
  refine ⟨J, hf.of_le op inf_le_left, inf_le_left, ?_, ?_, fun g hg e => (mem g).mpr ⟨hg, e⟩⟩
  · have conj a (ha : a ∈ A) g (hg : g ∈ J) : a * g * a⁻¹ ∈ J := by
      refine (mem _).mpr ⟨H.mul_mem (H.mul_mem (le ha) hg.1) (H.inv_mem (le ha)), fun b hb => ?_⟩
      simpa [mul_assoc] using ((mem g).mp hg).2 _ (A.mul_mem hb ha)
    intro a ha
    exact Subgroup.mem_normalizer_iff.mpr fun g =>
      ⟨conj a ha g, fun hg => by simpa [mul_assoc] using conj _ (A.inv_mem ha) _ hg⟩
  · intro g hg
    simpa using ((mem g).mp hg).2 _ A.one_mem

theorem refine (hf : Full h H) {M : Subgroup (DAd S)} (ho : IsOpen (M : Set (DAd S)))
    (hm : ∀ x ∈ K q, sg h x ∈ M) :
    ∃ J, Full h J ∧ J ≤ H ∧ away q H ≤ Subgroup.normalizer (J : Set (DAd S)) ∧ J ≤ M := by
  obtain ⟨J, co, le, norm, sub, mem⟩ := core (A := away q H) hf.co inf_le_left ho
  refine ⟨J, ⟨co, fun hg => hf.proj (le hg), ?_⟩, le, norm, sub⟩
  intro x hx
  refine mem _ (hf.single hx) (fun a ha => ?_)
  rw [(commute_sg _ ha.2 x).eq, mul_inv_cancel_right]
  exact hm x hx

end Full

/-! ## Neat big level, by shrinking at p alone -/

def maximal (S : Finset Primes) : Subgroup (DAd S) :=
  (GLAd.K.subgroupOf _).prod (Subgroup.pi Set.univ (fun i : S => Dq.U i))

lemma co_maximal : (maximal S).IsCO :=
  (GLAd.co_K.subgroupOf (R.closed_away ..)).prod
    ⟨isCompact_univ_pi (fun i => (Dq.co_U i).isCompact),
     isOpen_set_pi (Set.finite_univ) (fun i _ => (Dq.co_U i).isOpen)⟩

lemma full_maximal (h : q ∉ S) : Full h (maximal S) where
  co := co_maximal
  proj {g} hg := by rw [DAd.split_apply]; exact (GLAd.mem_K _).mp hg.1 q
  single {x} hx :=
    ⟨show (sg h x).1.val ∈ GLAd.K by rwa [sg_fst, GLAd.single_mem_K],
     fun i _ => (Dq.U i).one_mem⟩

lemma rg_maximal (k : r ∈ S) {x} (hx : x ∈ Dq.U r) : rg k x ∈ maximal S := by
  refine ⟨GLAd.K.one_mem, fun i _ => ?_⟩
  let j : S := ⟨r, k⟩
  change (Pi.mulSingle j x : DR S) i ∈ Dq.U i
  by_cases e : i = j
  · subst i; rwa [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne e]; exact (Dq.U i).one_mem

abbrev Space (D : Definite S) := JL.Z D.Γ

structure Big (p : Primes) (D : Definite S) (H : Subgroup (DAd S)) : Prop where
  neat : Neat (Space D) H
  full {q : Primes} (h : q ∉ S) : q ≠ p → Full h H
  ram {r : Primes} (k : r ∈ S) : r ≠ p → ∀ x ∈ Dq.U r, rg k x ∈ H

variable [Definite.Theory]

private lemma big_aux (D : Definite S) {P : Type} [Group P] [TopologicalSpace P]
    [T2Space P] [IsTopologicalGroup P] [LocallyCompactSpace P] [TotallyDisconnectedSpace P]
    (f : DAd S →* P) (hc : Continuous f) (inj : Set.InjOn f D.Γ)
    (hs : ∀ q (h : q ∉ S), q ≠ p → ∀ x, f (sg h x) = 1)
    (hr : ∀ r (k : r ∈ S), r ≠ p → ∀ x, f (rg k x) = 1) :
    ∃ H, Big p D H := by
  obtain ⟨U, hu, hn⟩ := D.lattice.neat_of_local co_maximal f hc
    (fun _ hx e => inj hx D.Γ.one_mem (e.trans (map_one f).symm))
  obtain ⟨L, cl, hl⟩ := Subgroup.exists_co hu
  let H := maximal S ⊓ L.comap f
  have co : H.IsCO := co_maximal.of_le
    (co_maximal.isOpen.inter (cl.isOpen.preimage hc)) inf_le_left
  refine ⟨H, hn H inf_le_left (fun _ hx => hl hx.2), ?_, ?_⟩
  · intro q h ne
    exact ⟨co, fun hg => (full_maximal h).proj hg.1, fun hx =>
      ⟨(full_maximal h).single hx, show f _ ∈ L by rw [hs q h ne]; exact L.one_mem⟩⟩
  · intro r k ne x hx
    exact ⟨rg_maximal k hx, show f _ ∈ L by rw [hr r k ne]; exact L.one_mem⟩

theorem big (p : Primes) (D : Definite S) : ∃ H, Big p D H := by
  by_cases hp : p ∈ S
  · refine big_aux D (DAd.ram S p hp) (DAd.continuous_ram ..) (D.ram_injOn ..)
      (fun _ _ _ _ => rfl) ?_
    intro r k ne x
    have n : (⟨p, hp⟩ : S) ≠ ⟨r, k⟩ := fun e => ne.symm (congrArg Subtype.val e)
    change (Pi.mulSingle (⟨r, k⟩ : S) x : DR S) ⟨p, hp⟩ = 1
    rw [Pi.mulSingle_eq_of_ne n]
  · exact big_aux D (DAd.split S p) (DAd.continuous_split ..) (D.split_injOn _ hp)
      (fun _ h ne => split_sg_of_ne h ne.symm) (fun _ k _ => split_rg k)

end Raising
end OAI.NumberTheory.Transcendence.Modularity
