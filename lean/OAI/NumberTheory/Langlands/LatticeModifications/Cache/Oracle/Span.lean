module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle.Copies
import OAI.NumberTheory.Langlands.ClimbDirected

/-! # Spanning families in a positive region -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle
open _root_.CategoryTheory Flight Pair Filter Topology
open scoped Ac RankMetric

variable {C D : TriCat.{0}} {ι : Type} {E : Ac.{0}}
variable (s : Sky ι D E)

lemma obsAdd (x) : (observe s x).Additive :=
  ⟨fun {_ _ f g} => (s.test x).map_add (D.packMor f) (D.packMor g)⟩

/-- A family indexed by `I` spans at observations via some indices. -/
def Spans (a : ι → ℚ) {T : D} {I : Type} {X : I → D} (u : Set I)
    (q : ∀ i, X i ⟶ T) : Prop :=
  ∀ x, a ≤ x → ∀ {Z : E} (f g : (observe s x).obj T ⟶ Z),
    (∀ i ∈ u, (observe s x).map (q i) ≫ f = (observe s x).map (q i) ≫ g) → f = g

variable {s} {a : ι → ℚ}

lemma Spans.mono {T : D} {I : Type} {X : I → D} {u : Set I} {q : ∀ i, X i ⟶ T}
    (h : Spans s a u q) {b : ι → ℚ} (le : a ≤ b) : Spans s b u q :=
  fun x hx => h x (le.trans hx)

lemma Spans.more {T : D} {I J : Type} {X : I → D} {Y : J → D}
    {u : Set I} {v : Set J} {q : ∀ i, X i ⟶ T} {r : ∀ j, Y j ⟶ T}
    (h : Spans s a u q) (h' : ∀ i ∈ u, ∃ j ∈ v, ∃ t, q i = t ≫ r j) :
    Spans s a v r := by
  intro x hx Z f g eq
  apply h x hx
  intro i hi
  obtain ⟨j,hj,t,e⟩ := h' i hi
  rw [e,Functor.map_comp,Category.assoc,Category.assoc,eq j hj]

variable [Abel E] [Measured E] [LengthComplete E]

lemma Spans.chain {T : D} {B : ℕ → D} {q : ∀ n, B n ⟶ T}
    (h : Spans s a Set.univ q) (src : ∀ n, s.Lit a (B n)) (tgt : s.Lit a T)
    (step : ∀ n, ∃ u, q n = u ≫ q (n+1)) :
    s.Generates a q := by
  refine ⟨src,tgt,?_⟩
  intro x hx
  let R (n) := (s.map x (q n)).range
  have m : Monotone R := monotone_nat_of_le_succ fun n => by
    obtain ⟨u,e⟩ := step n
    unfold R
    rw [e]
    unfold Sky.map
    rw [AF.onTri_comp]
    exact Mor.range_seq_le ..
  let S := ⨆ n, R n
  have p : S.proj = 0 := by
    apply h x hx
    intro n _
    change s.map x (q n) ≫ₐ S.proj = s.map x (q n) ≫ₐ 0
    rw [Mor.seq_zero,← Mor.range_le_ker_iff,S.ker_proj]
    exact le_iSup R n
  have sup : (⨆ n, R n) = ⊤ := by
    change S = _
    rw [← S.ker_proj,p,Mor.ker_zero]

  have d : Tendsto R atTop (𝓝 ⊤) := sup ▸ tendsto_atTop_iSup m
  have dr : Tendsto (fun n => rk (R n)) atTop (𝓝 (len E (s.val x T))) := by
    rw [← Sb.rk_top]
    exact (continuous_rk.tendsto _).comp d
  rw [Draft.Generates, ← sub_self (len E (s.val x T))]
  exact tendsto_const_nhds.sub dr

private lemma exhaust {I : Type} {u : Set I} (h : u.Countable) :
    ∃ t : ℕ → Finset I, (∀ n i, i ∈ t n → i ∈ u) ∧ Monotone t ∧ ∀ i ∈ u, ∃ n, i ∈ t n := by
  classical
  rcases u.eq_empty_or_nonempty with rfl|hu
  · exact ⟨fun _ => ∅,by simp,monotone_const,by simp⟩
  let : Nonempty I := ⟨hu.some⟩
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_subset_range.mp h
  refine ⟨fun n => ((Finset.range n).image f).filter (· ∈ u),
    fun n i hi => (Finset.mem_filter.mp hi).2,
    fun n m e => Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.range_mono e)),?_⟩
  intro i hi
  obtain ⟨n,rfl⟩ := hf hi
  exact ⟨n+1,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr n.lt_succ_self),hi⟩⟩

variable {F : C ⥤ D} (p : s.Path F)
include p

abbrev stage (s : Sky ι D E) (F : C ⥤ D) (x : ι → ℚ) := F ⋙ observe s x


/-- An observational family lifts if it lifts on generators. -/
lemma descend {B T Z : C} {I : Type} {u : Set I} (c : u.Countable)
    (b : s.Lit 0 (F.obj B)) (t : s.Lit 0 (F.obj T)) (z : s.Lit 0 (F.obj Z))
    (q : I → (B ⟶ T)) (h : Spans s 0 u (fun i => F.map (q i)))
    (η : ∀ x, 0 ≤ x → ((stage s F x).obj T ⟶ (stage s F x).obj Z))
    (g : I → (B ⟶ Z))
    (comm : ∀ i ∈ u, ∀ x hx,
      (stage s F x).map (q i) ≫ η x hx = (stage s F x).map (g i)) :
    ∃ f : T ⟶ Z, ∀ x hx, (stage s F x).map f = η x hx := by
  obtain ⟨r,sub,m,e⟩ := exhaust c
  choose v l using fun n => copies p b (r n)
  have sp : Spans s 0 Set.univ (fun n => F.map ((v n).desc q)) := by
    apply h.more
    intro i hi
    obtain ⟨n,hn⟩ := e i hi
    refine ⟨n,trivial,F.map ((v n).put i),?_⟩
    rw [← F.map_comp,(v n).put_desc q i hn]
  let d (n) := (v n).desc (v (n+1)).put

  have step {Y : C} (w : I → (B ⟶ Y)) (n) :
      d n ≫ (v (n+1)).desc w = (v n).desc w := by
    apply (v n).joint
    intro i hi
    rw [← Category.assoc,(v n).put_desc _ i hi,(v n).put_desc _ i hi]
    exact (v (n+1)).put_desc _ i (m n.le_succ hi)
  have gen := sp.chain l t (fun n => ⟨F.map (d n), by rw [← F.map_comp,step]⟩)
  have lift (n) (x) (hx) :
      (stage s F x).map ((v n).desc q) ≫ η x hx = (stage s F x).map ((v n).desc g) := by
    let := p.exact.additive
    let := obsAdd s x
    apply ((v n).map (stage s F x)).joint
    intro i hi
    change (stage s F x).map ((v n).put i) ≫ _ =
      (stage s F x).map ((v n).put i) ≫ _
    rw [← Category.assoc, ← Functor.map_comp,← Functor.map_comp,
        (v n).put_desc _ i hi,(v n).put_desc _ i hi]
    exact comm i (sub n i hi) x hx
  obtain ⟨f,hf,-⟩ := p.oneGrid _ (fun n => (v n).desc g) gen z
    (fun n => ⟨d n, step q n, step g n⟩)
    (fun n x hx => by
      change _ ≤ (Mor.ofCat ((stage s F x).map ((v n).desc g))).ker
      rw [← lift n x hx]
      exact Mor.ker_le_seq _ _)
  refine ⟨f, fun x hx => sp x hx _ _ (fun n _ => ?_)⟩
  change (stage s F x).map ((v n).desc q) ≫ _ = (stage s F x).map ((v n).desc q) ≫ _
  rw [← Functor.map_comp,hf,lift]
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle
