module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Folio.PatrolReceipt
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal

/-!
# A partition by local observation pieces

Suppose `X` has an exhaustion (countable cover) by bounded pieces.
Assign marks to points of `X`:
choose one of these pieces visited by the orbit; return as mark
the transport set, closed and thickened to be compact open.
Only countably many marks; each has compact open stabilizer.

Thus for each mark-orbit, take representatives by choosing the
mark and using a transversal of labels at this stabilizer level.
A final refinement by the bounded pieces themselves ensures we
are looking at points in just one such piece.

See `PatrolReceipt` for counting trials here.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Folio

open Topology.Langlands

open MulAction Set TopologicalSpace MulOpposite Plaque
open scoped Pointwise

variable {J X : Type} [Group J] [TopologicalSpace J] [MulAction J X]

private lemma countable_cos (α : Type) [TopologicalSpace α] [SecondCountableTopology α] :
    {s : Set α | IsCompact s ∧ IsOpen s}.Countable := by
  apply ((countable_ofPred_finite_subset (countable_countableBasis α)).image
    (fun b => ⋃ i ∈ b, i)).mono
  rintro s ⟨hc,ho⟩
  have basis := isBasis_countableBasis α
  let b := {u ∈ countableBasis α | u ⊆ s}
  have cov : s ⊆ ⋃ i ∈ b, i := by
    intro x hx
    obtain ⟨i,ib,xi,sub⟩ := basis.exists_subset_of_mem_open hx ho
    exact mem_iUnion₂.mpr ⟨_,⟨ib,sub⟩,xi⟩
  obtain ⟨t,ht,fin,h⟩ := hc.elim_finite_subcover_image
    (fun u m => basis.isOpen m.1) cov
  exact ⟨t,⟨fin,fun _ m => (ht m).1⟩,h.antisymm' (iUnion₂_subset fun u m => (ht m).2)⟩

private lemma co_stab [IsTopologicalGroup J] {s : Set J}
    (h : s.Nonempty) (hc : IsCompact s) (ho : IsOpen s) :
    IsCO (stabilizer J s) := by
  obtain ⟨y,hy⟩ := h
  have opn := isOpen_left_stabilizer hc ho
  refine ⟨(hc.mul hc.inv).of_isClosed_subset
    ((stabilizer J s).isClosed_of_isOpen opn) ?_,opn⟩
  intro g hg
  have m : g • y ∈ s := mem_stabilizer_iff.mp hg ▸
    (show g • y ∈ g • s from ⟨y,hy,rfl⟩)
  exact ⟨_,m,_,inv_mem_inv.mpr hy,mul_inv_cancel_right _ _⟩

variable {A : Type}

private structure Registry (J : Type) [Group J] [TopologicalSpace J] [MulAction J X]
    (Z : A → Set X) where
  tag : X → A
  belongs (x) : x ∈ Z (tag x)
  mark : X → Set J
  equiv (g : J) (x) : mark (g • x) = g • mark x
  count : (range mark).Countable
  co (x) : IsCO (stabilizer J (mark x))
  same (x y) : (∀ (g : J) a, g • x ∈ Z a ↔ g • y ∈ Z a) →
    tag x = tag y ∧ mark x = mark y

private lemma same_pick {s t : Set A} (hs : s.Nonempty) (ht : t.Nonempty) (e : s = t) :
    hs.some = ht.some := by cases e; rfl

private lemma registry [IsTopologicalGroup J] [T2Space J] [SecondCountableTopology J]
    {U : Subgroup J} (co : IsCO U)
    (Z : A → Set X) (bd : ∀ a, BoundedPiece J (Z a)) (cov : ∀ x, ∃ a, x ∈ Z a) :
    Nonempty (Registry J Z) := by
  have dom (x) : {a | x ∈ Z a}.Nonempty := cov x
  let V (x : X) (a) : Set J := {g | g⁻¹ • x ∈ Z a}
  have hit (x) : {a | (V x a).Nonempty}.Nonempty := by
    obtain ⟨a,h⟩ := cov x
    exact ⟨a,1,by simpa [V]⟩
  let raw x := V x (hit x).some
  let mark x := closure (raw x) * (U : Set J)
  have hc (x) : IsCompact (mark x) := by
    obtain ⟨C,c,m⟩ := bd (hit x).some x
    exact (c.inv.closure_of_subset (fun _ h => m _ h)).mul co.isCompact
  have ho (x) : IsOpen (mark x) := co.isOpen.mul_left
  refine ⟨⟨fun x => (dom x).some,fun x => (dom x).some_mem,mark,?_,?_,?_,?_⟩⟩
  · intro g x
    have e a : V (g • x) a = g • V x a := by
      ext h
      simp [mem_smul_set_iff_inv_smul_mem,V,smul_eq_mul,mul_smul]
    have eq : (hit (g • x)).some = (hit x).some := same_pick _ _ (by
      ext a; simp [e])
    dsimp [mark,raw]
    rw [eq,e,closure_smul,← singleton_smul,← singleton_smul (a := g) (t := _ * _)]
    exact mul_assoc ..
  · apply (countable_cos J).mono
    rintro _ ⟨x,rfl⟩
    exact ⟨hc x,ho x⟩
  · intro x
    have ne : (raw x).Nonempty := (hit x).some_mem
    exact co_stab (ne.closure.mul ⟨1,U.one_mem⟩) (hc x) (ho x)
  · intro x y h
    refine ⟨same_pick _ _ (Set.ext fun a => by simpa using h 1 a),?_⟩
    have e : V x = V y := funext fun a => Set.ext fun _ => h _ a
    dsimp [mark,raw]
    rw [same_pick (hit x) (hit y) (by rw [e]),e]

variable {D H : Type} [MulAction Jᵐᵒᵖ D] [Group H]
  [TopologicalSpace D] [TopologicalSpace H]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  {G : Geo J D H}

/-- One transversal. -/
private structure Sheets (G : Geo J D H) (K : Subgroup J) where
  foot : ℕ → G.Foot
  cov : ⋃ n, (foot n).tube K = univ
  dis : Pairwise (fun i j => Disjoint ((foot i).tube K) ((foot j).tube K))
  inj (n) : (foot n).Reads K

variable (ok : G.OK)
include ok

/-- Use after pre-transport by r. -/
private lemma sheet_cover {K : Subgroup J} (S : Sheets G K) (d : D) (r : J) :
    ∃ n, ∃ h ∈ (S.foot n).mask, ∃ k ∈ K, ∃ v,
      G.view (S.foot n).base (h,k*r,v) = d := by
  obtain ⟨n,⟨h,k,v⟩,⟨hh,hk,-⟩,e⟩ := mem_iUnion.mp
    (S.cov.symm ▸ mem_univ (G.view d (1,r⁻¹,1)))
  refine ⟨n,h,hh,k,hk,v, Eq.trans ?_ (ok.view_one d)⟩
  apply_fun (G.view · (1,r,1)) at e
  simpa [ok.act] using! e

private lemma sheet_unique {K : Subgroup J} (S : Sheets G K)
    {n n' h h' g g' v v'}
    (hh : h ∈ (S.foot n).mask) (hh' : h' ∈ (S.foot n').mask)
    (e : G.view (S.foot n).base (h,g,v) = G.view (S.foot n').base (h',g',v'))
    (k : g' * g⁻¹ ∈ K) : n = n' ∧ h = h' ∧ g = g' := by
  apply_fun (G.view · (1,g⁻¹,1)) at e
  simp [ok.act] at e
  have eq : n = n' := by
    by_contra ne
    exact disjoint_left.mp (S.dis ne)
      ⟨(h,1,v),⟨hh,K.one_mem,trivial⟩,e⟩
      ⟨_,⟨hh',k,trivial⟩,rfl⟩
  subst n'
  have f := S.inj n ⟨subset_closure hh,K.one_mem,trivial⟩
    ⟨subset_closure hh',k,trivial⟩ e
  simp only [Prod.mk.injEq] at f
  exact ⟨rfl,f.1,(mul_inv_eq_one.mp f.2.1.symm).symm⟩

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  [Nonempty D]

private lemma sheets {K : Subgroup J} (co : IsCO K) : Nonempty (Sheets G K) := by
  obtain ⟨f,inj,-,dis,-,cov⟩ := ok.countable_tubes co .univ
    (fun _ _ => rfl) (fun _ => univ) (fun _ => Filter.univ_mem)
  exact ⟨⟨f,cov,dis,inj⟩⟩

/-- A partition by charts. Lots defined by the bounded-piece tests
and change of markings alone. -/
public theorem chart_partition {U : Subgroup J} (co : IsCO U)
    [Countable A] (Z : A → Set X)
    (bd : ∀ a, BoundedPiece J (Z a)) (cov : ∀ x, ∃ a, x ∈ Z a) :
    ∃ (ι : Type) (q : ι → Chart G X), Countable ι ∧ Packing q ∧ Cover q ∧
      (∀ i, ∃ a, (q i).lot ⊆ Z a) ∧
      (∀ i x y, (∀ (g : J) a, g • x ∈ Z a ↔ g • y ∈ Z a) →
        (x ∈ (q i).lot ↔ y ∈ (q i).lot)) := by
  obtain ⟨R⟩ := registry co Z bd cov
  let orb x := orbit J (R.mark x)
  have cnt : (range orb).Countable := by
    simpa [← range_comp] using! R.count.image (orbit J)
  let := cnt.to_subtype
  choose y eq using fun i : range orb => i.2
  let S i := (sheets ok (R.co (y i))).some
  let C (i : range orb) (a : A) := {x | R.mark x = R.mark (y i) ∧ R.tag x = a}
  have sub i a : C i a ⊆ Z a := fun x h => h.2 ▸ R.belongs x
  have hC i a : BoundedPiece J (C i a) := by
    intro x
    obtain ⟨_,c,m⟩ := bd a x
    exact ⟨_,c,fun g h => m g (sub i a h)⟩
  let q (p : range orb × ℕ × A) : Chart G X :=
    ⟨(S p.1).foot p.2.1, _, hC p.1 p.2.2⟩
  refine ⟨_, q, inferInstance, ?_, ?_, fun p => ⟨_,sub p.1 p.2.2⟩, ?_⟩
  · intro d x
    have uniq {i} {g : J} (h : R.mark (g • x) = R.mark (y i)) :
        orb x = i.val := by
      rw [R.equiv] at h
      rw [← eq]
      dsimp only [orb]
      rw [← h, orbit_smul]
    rintro ⟨⟨i,n,a⟩,h,g⟩ ⟨hh,⟨m,t⟩,v,e⟩ ⟨⟨i',n',a'⟩,h',g'⟩ ⟨hh',⟨m',t'⟩,v',e'⟩
    dsimp only [q] at hh m t e hh' m' t' e'
    subst a a'
    have ei : i = i' := Subtype.ext ((uniq m).symm.trans (uniq m'))
    subst i'
    have k : g' * g⁻¹ ∈ stabilizer J (R.mark (y i)) := by
      rw [R.equiv] at m m'
      apply mem_stabilizer_iff.mpr
      calc
        _ = (g' * g⁻¹) • g • R.mark x := by rw [m]
        _ = _ := by rw [mul_smul,inv_smul_smul,m']
    obtain ⟨rfl,rfl,rfl⟩ := sheet_unique ok (S i) hh hh'
      (v:=v) (v':=v') (e.trans e'.symm) k
    rfl
  · intro d x
    let i : range orb := ⟨_,mem_range_self x⟩
    obtain ⟨r,m⟩ : R.mark (y i) ∈ orb x := by
      rw [← show orb (y i) = orb x from eq i]
      exact mem_orbit_self _
    change r • R.mark x = _ at m
    obtain ⟨n,h,hh,k,hk,v,e⟩ := sheet_cover ok (S i) d r
    refine ⟨(i,n,_),h,k*r,hh,⟨?_,rfl⟩,v,e⟩
    change R.mark _ = R.mark (y i)
    rw [R.equiv,mul_smul,m]
    exact mem_stabilizer_iff.mp hk
  · intro p x x' h
    obtain ⟨t,m⟩ := R.same x x' h
    simp only [q,C,mem_ofPred,t,m]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Folio
