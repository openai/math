module

public import OAI.NumberTheory.Transcendence.MixedTate.Transfers.RH.Pointed
public import OAI.NumberTheory.Transcendence.MixedTate.Transfers.Basis

/-!
## Orbit codes

Effective correspondences of constant degree, modulo splittings
into two effective correspondences of lower constant degree.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Transfers

namespace Cycle.HasDegree

variable {k : Type} [Field k] {S T X Y : SchFT k} {c c' : Cycle S X} {d e : ℕ}

lemma pre (h : c.HasDegree d) (i : T ⟶ S) : (pre i c).HasDegree d := fun _ => h _

lemma post_iff (f : X ⟶ Y) : (post f c).HasDegree d ↔ c.HasDegree d := by simp [HasDegree]

lemma post (h : c.HasDegree d) (f : X ⟶ Y) : (post f c).HasDegree d :=
  (post_iff f).mpr h

lemma add (h : c.HasDegree d) (h' : c'.HasDegree e) : (c+c').HasDegree (d+e) := by
  intro s; simp [h s,h' s]

lemma zero_iff : c.HasDegree 0 ↔ c = 0 := by
  constructor
  · exact fun h => ext fun s => Multiset.card_eq_zero.mp (h s)
  · rintro rfl
    simp [HasDegree]

lemma graph (f : S ⟶ X) : (graph f).HasDegree 1 := by simp [HasDegree]

lemma unique [Nonempty S.X] (h : c.HasDegree d) (h' : c.HasDegree e) : d = e := by
  obtain ⟨s,-⟩ := GP.support_surjective S (Classical.arbitrary _)
  exact (h s).symm.trans (h' s)

lemma exists_mem (h : c.HasDegree d) (hd : 0 < d) (s : GP S) :
    ∃ x, x ∈ c s := by
  rw [← Multiset.card_pos_iff_exists_mem,h s]; exact hd

end Cycle.HasDegree

namespace RH

variable {k : Type} [Field k]
variable {S T X Y : SchFT k} {d : ℕ}
open _root_.OAI.NumberTheory.Transcendence.MixedTate.Transfers.Cycle

open TopologicalSpace in
lemma connectedComponent_open {α : Type*} [TopologicalSpace α] [NoetherianSpace α]
    (x : α) : IsOpen (connectedComponent x) := by
  have : Finite (irreducibleComponents α) :=
    NoetherianSpace.finite_irreducibleComponents
  have : Finite (ConnectedComponents α) := by
    choose pick hp using (show ∀ t : irreducibleComponents α, ∃ y, y ∈ t.val from fun t => t.2.1.1)
    refine Finite.of_surjective (fun t => ConnectedComponents.mk (pick t)) ?_
    intro u
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe u
    let t : irreducibleComponents α := ⟨_,irreducibleComponent_mem_irreducibleComponents y⟩
    exact ⟨t,ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq
      (t.2.1.isConnected.isPreconnected.subset_connectedComponent (hp t) mem_irreducibleComponent))⟩
  have : T1Space (ConnectedComponents α) := by
    constructor
    intro u
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe u
    rw [← ConnectedComponents.isQuotientMap_coe.isClosed_preimage, connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  rw [← connectedComponents_preimage_singleton]
  exact (isClosed_compl_iff.mp (Set.toFinite _).isClosed).preimage ConnectedComponents.continuous_coe

lemma connected (s : S.X) :
    ∃ (T : SchFT k) (i : T ⟶ S),
      Etale i.hom ∧ s ∈ Set.range i.hom ∧ ConnectedSpace T.X := by
  let U : S.X.Opens := ⟨connectedComponent s,connectedComponent_open s⟩
  refine ⟨_,S.openImm U,inferInstance,?_,?_⟩
  · rw [SFT.openImm_hom,U.range_ι]
    exact mem_connectedComponent
  · exact isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := s))

lemma smooth_of_etale (i : T ⟶ S) [Etale i.hom] [Smooth S.π] : Smooth T.π := by
  rw [← i.over]; infer_instance

lemma connected' {S : SmFT k} (s : S.X) :
    ∃ (T : SmFT k) (i : T ⟶ S),
      Etale i.base.hom ∧ s ∈ Set.range i.base.hom ∧ ConnectedSpace T.X := by
  obtain ⟨T,i,e,a,b⟩ := connected s
  exact ⟨@SmFT.mk _ _ T (smooth_of_etale i),⟨i⟩,e,a,b⟩

def Split (d : ℕ) (c : Cycle S X) : Prop :=
  ∃ m < d, ∃ n < d, m+n = d ∧ ∃ a b : Cycle S X, a.HasDegree m ∧ b.HasDegree n ∧ a+b = c

namespace Split

variable {c : Cycle S X}

lemma map (h : Split d c) (f : Cycle S X →+ Cycle T Y)
    (hf : ∀ ⦃m⦄ x, x.HasDegree m → (f x).HasDegree m) : Split d (f c) := by
  obtain ⟨_,hm,_,hn,r,_,_,a,b,rfl⟩ := h
  exact ⟨_,hm,_,hn,r,_,_,hf _ a,hf _ b,(map_add _ _ _).symm⟩

lemma pre (h : Split d c) (i : T ⟶ S) : Split d (pre i c) :=
  h.map _ (fun _ _ g => g.pre i)

lemma post (h : Split d c) (f : X ⟶ Y) : Split d (post f c) :=
  h.map _ (fun _ _ g => g.post f)

lemma not_one : ¬ Split 1 c := by
  rintro ⟨m,_,n,_,_,_⟩; omega

lemma of_sum [DegreeResult] [CharZero k] [Smooth S.π] [ConnectedSpace S.X]
    {a b : Cycle S X} (ha : a ≠ 0) (hb : b ≠ 0) (hc : (a+b).HasDegree d) :
    Split d (a+b) := by
  obtain ⟨m,hm⟩ := DegreeResult.degree a
  obtain ⟨n,hn⟩ := DegreeResult.degree b
  have m0 : m ≠ 0 := by rintro rfl; exact ha (HasDegree.zero_iff.mp hm)
  have n0 : n ≠ 0 := by rintro rfl; exact hb (HasDegree.zero_iff.mp hn)
  have eq := (hm.add hn).unique hc
  exact ⟨m,by omega,n,by omega,eq,a,b,hm,hn,rfl⟩

lemma indec [DegreeResult] [CharZero k] [Smooth S.π] [ConnectedSpace S.X]
    (hd : 0 < d) (hc : c.HasDegree d) (h : ¬ Split d c) : c.Indec := by
  constructor
  · exact fun e => hd.ne' (hc.unique (HasDegree.zero_iff.mpr e))
  · rintro a b rfl
    by_contra! hn
    exact h (of_sum hn.1 hn.2 hc)

end Split

@[implicit_reducible]
def orbit (X : SchFT k) (d : ℕ) : Code k where
  Lab S := {c : Cycle S.toSFT X // c.HasDegree d}
  res i c := ⟨_,c.2.pre i.base⟩
  bad c := Split d c.1
  unit c := Subtype.ext (pre_id c.1)
  comp _ _ _ := Subtype.ext (pre_comp ..)
  closed i _ h := h.pre i.base

end RH
end OAI.NumberTheory.Transcendence.MixedTate.Transfers
