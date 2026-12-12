module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerGlue

/-!
# Subgroup connectivity via Sylow normalizers

Inspired by Lemke Oliver and Smith (arXiv:2405.08383 §2).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Subgroup

variable {G Q : Type} [Group G] [Group Q]
  {q : G →* Q} {P : Subgroup G → Prop} (r : Propagation q P)
  {p : ℕ} [Fact p.Prime]


include r in
/-- Propagate to non-full subgroups by enlarging. -/
lemma Propagation.nonfull (B : Subgroup G) (hB : B.map q = ⊤) (hb : P B)
    (H : Subgroup G) (hz : center G ≤ H) (h : H.map q ≠ ⊤) : P H := by
  let K := (H.map q).comap q
  have hk : H ≤ K := le_comap_map q H
  have hk' : K ≠ ⊤ := by
    intro e
    exact h (top_le_iff.mp ((le_of_eq hB.symm).trans ((Subgroup.map_mono
      (show B ≤ K from e.symm ▸ le_top)).trans (map_comap_le _ _))))
  refine r.down hk (r.up inf_le_right (hz.trans hk) hk' ?_ (r.down inf_le_left hb))
  intro x hx
  obtain ⟨b,hb,rfl⟩ := show x ∈ B.map q by rw [hB]; trivial
  exact ⟨b,⟨hb,show q b ∈ H.map q from map_comap_le _ _ hx⟩,rfl⟩


variable [Finite G] [IsMulCommutative Q]

open scoped IsMulCommutative in
/-- Frattini: Sylow normalizers hit abelian quotients. -/
lemma normalizer_map (q : G →* Q) (S : Sylow p G) :
    q.range ≤ (normalizer S).map q := by
  let N := (S.map q).comap q
  rw [q.range_eq_map, ← S.normalizer_sup_eq_top' (show S ≤ N from le_comap_map _ _),
    Subgroup.map_sup]
  exact sup_le le_rfl ((map_comap_le _ _).trans (Subgroup.map_mono le_normalizer))


include r in
lemma Propagation.via_normalizer
    (H : Subgroup G) (hz : center G ≤ H) (hne : H ≠ ⊤)
    (S : Sylow p H) (h : P (normalizer (S.map H.subtype))) : P H := by
  refine r.up (map_subtype_le (normalizer S)) hz hne ?_
    (r.down (le_normalizer_map _) h)
  rw [map_map]
  simpa only [MonoidHom.range_comp,range_subtype] using normalizer_map (q.comp H.subtype) S

include r in
omit [IsMulCommutative Q] in
lemma Propagation.conjugacy (S : Sylow p G) (h : P (normalizer S)) (S' : Sylow p G) :
    P (normalizer S') := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G S' S
  exact r.twist g (fun x hx => (le_normalizer_map (H := S') (MulAut.conj g).toMonoidHom)
    ⟨_,hx,rfl⟩) h


include r in
lemma Propagation.of_sylow
    (hc : ∀ T : Subgroup G, T.Normal → IsPGroup p T → T ≤ center G)
    (S : Sylow p G) (h : P (normalizer S))
    (T : Subgroup G) (ht : IsPGroup p T) (hz : ¬ T ≤ center G) :
    P (normalizer T) := by
  revert T
  refine fun T => wellFounded_gt.induction
    (C := fun T : Subgroup G => IsPGroup p T → ¬ T ≤ center G → P (normalizer T)) T ?_
  · intro T ih ht hz
    let H : Subgroup G := normalizer T
    have hH : H ≠ ⊤ := fun e => hz (hc T (normalizer_eq_top_iff.mp e) ht)
    obtain ⟨U,hu⟩ := (ht.comap_of_injective H.subtype H.subtype_injective).exists_le_sylow
    have e : (T.comap H.subtype).map H.subtype = T :=
      (subgroupOf_map_subtype _ _).trans (inf_of_le_left le_normalizer)
    rcases (le_trans (le_of_eq e.symm) (Subgroup.map_mono hu)).eq_or_lt with eq|lt
    · suffices hn : ¬ p ∣ T.index from r.conjugacy S h (ht.toSylow hn)
      obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp ht
      have m : (T.comap H.subtype).index ≡ T.index [MOD p] :=
        Sylow.card_quotient_normalizer_modEq_card_quotient hn
      rw [map_subtype_inj.mp (e.trans eq)] at m
      exact fun hd => U.not_dvd_index ((m.dvd_iff dvd_rfl).mpr hd)
    · exact r.via_normalizer H (center_le_normalizer _) hH U
        (ih _ lt (U.isPGroup'.map _) (fun he => hz (lt.le.trans he)))


theorem glues_of_central
    (hq : Function.Surjective q) (hz : center G ≠ ⊤)
    (hc : ∀ p : ℕ, p.Prime → ∀ T : Subgroup G, T.Normal → IsPGroup p T → T ≤ center G) :
    Glues q := by
  by_cases hz' : (center G).map q = ⊤
  · refine ⟨center G,le_rfl,hz,hz',?_⟩
    intro P r hb H h h'
    exact r.up h h h' (by rw [hz']; exact le_top) hb
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (index_eq_one.not.mpr hz')
  have : Fact p.Prime := ⟨hp⟩
  let S : Sylow p G := Classical.ofNonempty
  have hs : (normalizer S).map q = ⊤ :=
    top_le_iff.mp ((q.range_eq_top_of_surjective hq).symm.le.trans (normalizer_map q S))
  refine ⟨normalizer S,center_le_normalizer _,?_,hs,?_⟩
  · intro e
    have h := hc p hp _ (normalizer_eq_top_iff.mp e) S.isPGroup'
    exact S.not_dvd_index (hd.trans ((index_dvd_of_le (Subgroup.map_mono h)).trans
      (index_map_dvd _ hq)))
  intro P r hb H h hne
  by_cases hf : H.map q = ⊤
  · let U : Sylow p H := Classical.ofNonempty
    refine r.via_normalizer H h hne U (r.of_sylow (hc p hp) S hb _ (U.isPGroup'.map _) ?_)
    intro he
    apply U.not_dvd_index
    refine hd.trans ((index_dvd_of_le (Subgroup.map_mono he)).trans ?_)
    rw [map_map]
    exact index_map_dvd _ (MonoidHom.range_eq_top.mp (by rwa [MonoidHom.range_comp,range_subtype]))

  · exact r.nonfull _ hs hb H h hf

/-- Condition coming from a faithful primitive representation. -/
def Centrality (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H ≤ center G

omit [Finite G] in
lemma Centrality.not_nil (h : Centrality G) (hz : center G ≠ ⊤) :
    ¬Group.IsNilpotent G := by
  intro hn
  have := QuotientGroup.nontrivial_iff.mpr hz
  refine Group.IsNilpotent.center_ne_bot (G ⧸ center G) (bot_unique ?_)
  let q := QuotientGroup.mk' (center G)
  intro x hx
  let T := zpowers x
  have : T.Normal := ⟨fun y hy z => by
    rw [mem_center_iff.mp (zpowers_le.mpr hx hy) z, mul_inv_cancel_right]
    exact hy⟩
  let H := T.comap q
  let f := (q.comp H.subtype).codRestrict T (fun g => g.prop)
  have hf : f.ker ≤ center H := by
    intro g hg
    have hg' : g.val ∈ center G := QuotientGroup.eq_one_iff _ |>.mp
      (congrArg Subtype.val (show f g = 1 from hg))
    exact mem_center_iff.mpr fun t => Subtype.ext (mem_center_iff.mp hg' t.val)
  have he := h H inferInstance (f.isMulCommutative_of_isCyclic_of_ker_le_center hf)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center G) x
  exact QuotientGroup.eq_one_iff _ |>.mpr (he (show q g ∈ T from mem_zpowers _))


open scoped IsMulCommutative in
lemma Centrality.glues (h : Centrality G) (hz : center G ≠ ⊤)
    (hq : Function.Surjective q) (hd : center G ⊓ q.ker = ⊥) :
    Glues q := by
  refine glues_of_central hq hz ?_
  intro p hp T ht hpt
  have : Fact p.Prime := ⟨hp⟩
  let H := T ⊓ q.ker
  have hn : H = ⊥ := by
    have : Group.IsNilpotent H := hpt.to_inf_left.isNilpotent
    have hc := h ((center H).map H.subtype) inferInstance inferInstance
    by_contra hne
    have := H.nontrivial_iff_ne_bot.mpr hne
    refine Group.IsNilpotent.center_ne_bot H (bot_unique fun g hg => ?_)
    exact Subtype.ext (show g.val ∈ (⊥ : Subgroup G) by
      rw [← hd]; exact ⟨hc ⟨_,hg,rfl⟩,g.prop.2⟩)
  let f := q.comp T.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_one f).mpr fun g hg =>
    Subtype.ext (show g.val ∈ (⊥ : Subgroup G) by rw [← hn]; exact ⟨g.prop,hg⟩)
  exact h T ht ⟨⟨fun x y => hf (by rw [map_mul,map_mul,mul_comm])⟩⟩

end Artin.Brauer

end OAI.NumberTheory.Transcendence
