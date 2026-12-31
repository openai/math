module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle.Ledger

/-!
# Folding the coefficient pack over a finite partition

Each restriction to a decided mask factors through the pack.
Hence successive packs along a refining sequence lift together if
the liability budget is met and the sequence sees a spanning set.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle
open _root_.CategoryTheory Flight Filter
variable {M : Type} [GeneralizedBooleanAlgebra M]

private lemma cover (Ω : M) {u : Set M} (c : u.Countable) :
    ∃ t : ℕ → Finpartition Ω, Antitone t ∧ ∀ i ∈ u, ∃ n, Mask.Decides (t n) i := by
  classical
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_subset_range.mp c
  choose g hg using fun n => (Mask.eventually_decides Ω (f n)).exists
  let t : ℕ → Finpartition Ω := Nat.rec (g 0) fun n p => p ⊓ g (n+1)
  refine ⟨t,antitone_nat_of_succ_le (fun _ => inf_le_left),?_⟩
  intro i hi
  obtain ⟨n,rfl⟩ := hf hi
  exact ⟨n,(hg n).mono (by cases n with | zero => exact le_rfl | succ => exact inf_le_right)⟩


variable {C D : TriCat.{0}} {ι : Type} {E : Ac.{0}} [Abel E] [Measured E]
variable {F : C ⥤ D} {B : C} {T : D} {s : Sky ι D E} {a : ι → ℚ}
variable {Ω : M} {q : M → (F.obj B ⟶ T)}

omit [GeneralizedBooleanAlgebra M] in
private lemma visit {Y : C} {u : Finset M} (v : Copies B u) [F.Additive]
    (r : F.obj Y ⟶ T)
    (h : ∀ i ∈ u, ∃ f, q i = F.map f ≫ r) :
    ∃ f, (v.map F).desc q = F.map f ≫ r := by
  classical
  let g i := if hi : i ∈ u then (h i hi).choose else 0
  refine ⟨v.desc g,(v.map F).joint _ _ (fun i hi => ?_)⟩
  rw [(v.map F).put_desc q i hi,← Category.assoc]
  change _ = (F.map (v.put i) ≫ _) ≫ _
  rw [← F.map_comp,v.put_desc g i hi]
  dsimp only [g]
  rw [dite_eq_left hi]
  exact (h i hi).choose_spec

private lemma pick [F.Additive] (add : Mask.Add q) (supp : ∀ i, q (Ω ⊓ i) = q i)
    {p : Finpartition Ω} {i : M}
    (v : Copies B p.parts) (h : Mask.Decides p i) :
    ∃ f, q i = F.map f ≫ (v.map F).desc q := by
  classical
  refine ⟨∑ j ∈ p.parts with j ≤ i, v.put j, ?_⟩

  rw [F.map_sum,Preadditive.sum_comp]
  refine ((add.sum_filter h).trans (supp i)).symm.trans (Finset.sum_congr rfl ?_)
  intro j hj
  exact ((v.map F).put_desc q j (Finset.mem_filter.mp hj).1).symm

private lemma insure [F.Additive] (k : s.Path F)
    {μ : M → ℝ} (add : Mask.Add μ)
    (fee : ∀ i ≤ Ω, s.Relates F (q i) (μ i)) (p : Finpartition Ω) (v : Copies B p.parts) :
    s.Relates F ((v.map F).desc q) (μ Ω) := by
  rw [← add.sum_parts p, ← Finset.sum_attach]
  refine k.collect (fun i : p.parts => v.put i) (fun i => v.get i) ?_ (fun i => μ i) ?_
  · exact (Finset.sum_attach p.parts (fun i => v.get i ≫ v.put i)).trans v.sum
  intro i
  change s.Relates F ((v.map F).put i ≫ (v.map F).desc q) _
  rw [(v.map F).put_desc q i i.property]
  exact fee i (p.le i.property)

lemma liftAll [LengthComplete E] (k : s.Path F)
    (le : Sky.Left a) (b : s.Lit a (F.obj B)) (t : s.Lit a T)
    (add : Mask.Add q) (supp : ∀ i, q (Ω ⊓ i) = q i)
    {μ : M → ℝ} (mass : Mask.Add μ)
    (fee : ∀ i ≤ Ω, s.Relates F (q i) (μ i))
    (budget : μ Ω ≤ len E (s.val 0 T))
    {u : Set M} (c : u.Countable) (h : Spans s a u q) :
    Nonempty (Ledger q Set.univ) := by
  classical
  refine universal k ⟨_,le,b⟩ ⟨_,le,t⟩ c (h.mono le.nonpos) ?_
  intro w sub hw
  obtain ⟨p,m,d⟩ := cover Ω hw
  let := k.exact.additive
  choose v l using fun n => copies k b (p n).parts
  let r (n) := ((v n).map F).desc q
  have edge (i) (hi : i ∈ w) : ∃ n f, q i = F.map f ≫ r n := by
    obtain ⟨n,hn⟩ := d i hi
    exact ⟨n,pick add supp (v n) hn⟩
  have sp : Spans s a Set.univ r := by
    apply h.more
    intro i hi
    obtain ⟨n,f,e⟩ := edge i (sub hi)
    exact ⟨n,trivial, F.map f,e⟩
  have step (n) : ∃ f, r n = F.map f ≫ r (n+1) :=
    visit (v n) _ fun i hi =>
      pick add supp _ ((Mask.decides_part hi).mono (m n.le_succ))
  have gen := sp.chain l t (fun n => let ⟨f,e⟩ := step n; ⟨_,e⟩)

  obtain ⟨X,e,f,hf⟩ := k.lift r le gen
    (fun n => let ⟨_,h⟩ := step n; ⟨_,h.symm⟩)
    (fun n => (insure k mass fee (p n) (v n)).mono budget)
  have also (i : M) : ∃ g : B ⟶ X, i ∈ w → F.map g ≫ e.hom = q i := by
    by_cases hi : i ∈ w
    · obtain ⟨n,g,eq⟩ := edge i hi
      exact ⟨g ≫ f n,fun _ => by rw [F.map_comp,Category.assoc,hf,eq]⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose g hg using also
  exact ⟨⟨X,e,g,hg⟩⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle
