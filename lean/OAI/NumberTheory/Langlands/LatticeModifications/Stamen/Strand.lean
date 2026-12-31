module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Node
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Infuse
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Arsenal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Exact-width plain words for ignition
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Supply Filter Spin Iris Cuisine
open scoped Ac Topology

variable {I : Type} {s : Station I} {x y : Qty} {A D : I → Tokens} {m : I → Marker}

/-- Amber from a literal-width word, also regular. -/
structure Strand (s : Station I) (x : Qty) (A : I → Tokens) (m : I → Marker) : Prop
    extends Amber s x A m where
  regular : ∀ᶠ i in s.U.f, (A i).Regular
  width : ∀ᶠ i in s.U.f, (A i).width = x

/-- Payload at literal width, with steps only. -/
structure Fleck (s : Station I) (x : Qty) (D : I → Tokens) : Prop
    extends Iris.Payload s x D where
  steps : ∀ᶠ i in s.U.f, (D i).Steps
  width : ∀ᶠ i in s.U.f, (D i).width = x

theorem fleck (stock : WellStocked s.U s.K s.F) (hx : s.F.White x)
    (ha : RoleSpare s.U A) :
    ∃ D, Fleck s x D ∧ (∀ᶠ i in s.U.f, Disjoint (A i) (D i)) ∧
      ∀ᶠ i in s.U.f, ∀ m : Marker, m.word ⊆ (s.K i).tokens → (s.K i).Before (D i) m.word := by
  obtain ⟨l,h⟩ := stock.has_opening
  have r : ManyRoles s.U (fun _ => Set.univ) :=
    ⟨0,.of_forall fun _ n => ⟨n,by simp⟩⟩
  obtain ⟨_,d,f⟩ := h.fresh r ha
  obtain ⟨u,k⟩ := d.bar (Wallet.const h.1 (x := 0) (fun _ _ => rfl)) (Wallet.const h.1 hx.supports)
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => hx.nonneg)
  simp only [sub_zero] at k
  refine ⟨_,⟨⟨hx,u, (Approaches.const hx.supports).congr (k.mono fun _ e => e.2.symm)⟩,
    .of_forall (fun _ => Lane.bar_steps),k.mono fun _ e => e.2⟩,?_,?_⟩
  · exact (k.and f).mono fun _ e => Finset.disjoint_of_subset_right e.1.1 e.2
  · exact ((k.and h.2).and d.role.le).mono fun _ e =>
      e.1.2.before e.2 e.1.1.1 Lane.bar_steps.unmarked

lemma Fleck.strand (d : Fleck s x D) (h : Final s m) : Strand s x (mark m D) m := by
  have b := h.later _ d.usage.spare d.usage.valid
  refine ⟨⟨d.node_final h,d.steps.mono fun _ e => (Marker.plain _).union e.plain⟩,?_,?_⟩
  · exact (h.valid.and d.usage.regular).mono fun _ e => e.1.1.regular.union e.2
  · exact (b.and d.width).mono fun i e => by
      rw [mark,Tokens.width_union e.1.disjoint.symm,Marker.width,zero_add,e.2]

lemma strand (stock : WellStocked s.U s.K s.F) (hx : s.F.White x) (h : Final s m) :
    ∃ A, Strand s x A m := by
  obtain ⟨_,d,-⟩ := fleck stock hx h.roleSpare
  exact ⟨_,d.strand h⟩

private lemma bounds (F : Face) (x : Qty) (h : F.supports x) : ∃ R : ℝ, ∀ i, (x i : ℝ) ≤ R := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i : F => (x i : ℝ))).bddAbove
  refine ⟨max 0 b, fun i => ?_⟩
  by_cases hi : i ∈ F
  · exact (hb ⟨⟨i,hi⟩,rfl⟩).trans (le_max_right ..)
  · rw [h i hi]; simp

private lemma box {R : ℝ} (h : Allowed s.U s.K s.F A)
    (w : ∀ᶠ i in s.U.f, (A i).width = x) (hx : s.F.White x) (bound : ∀ i, (x i : ℝ) ≤ R) :
    ∀ᶠ i in s.U.f, Supply.Box s.F (s.K i) R (A i) := by
  filter_upwards [h.valid,h.fits,w] with i a b rfl
  exact ⟨a,b,hx.supports,hx.nonneg,bound⟩

lemma Strand.extend (h : Strand s x A m) (stock : WellStocked s.U s.K s.F) (hy : s.F.White y) :
    ∃ D, Strand s (x+y) (fun i => A i ∪ D i) m ∧ ExtendsBy s A D m := by
  obtain ⟨D,d,f,j⟩ := fleck stock hy h.spare
  have b : ∀ᶠ i in s.U.f, (s.K i).Before (D i) (m i).word :=
    ((j.and h.marked).and h.allowed.valid).mono fun _ e => e.1.1 _ (e.1.2.1.subset.trans e.2)
  refine ⟨_,⟨⟨h.adjoin d.toPayload f b,
    (h.plain.and d.steps).mono fun _ e => e.1.union e.2.plain⟩,
    (h.regular.and d.steps).mono (fun _ e => e.1.union e.2.regular), ?_⟩,?_⟩
  · filter_upwards [f,h.width,d.width] with i hf hx hy
    rw [Tokens.width_union hf,hx,hy]
  · obtain ⟨R,hR⟩ := bounds _ _ h.white.supports
    obtain ⟨T,hT⟩ := bounds _ _ hy.supports
    refine ⟨max R T, ?_⟩
    filter_upwards [box h.allowed h.width h.white (fun i => (hR i).trans (le_max_left _ T)),
      box d.usage.toAllowed d.width hy (fun i => (hT i).trans (le_max_right R _)),
      h.marked,f,b] with i a u g hf hb
    exact ⟨⟨a,g.1,g.2.1⟩,u,hf,hb⟩

variable {M : Machine I} (E : Battery M)

lemma Strand.swell (h : Strand s x A m) {a : ℝ}
    (hE : Tendsto (fun i => s.unit m i * (M.bench i).rank (E i)) s.U.f (𝓝 a)) :
    Swell M s x (post A E) (fun _ => x) m a := by
  have use : (post A E).use = A := by
    funext i
    simp only [Batch.use, word_post]
    change (Finset.univ.biUnion fun _ : Unit => A i) = A i
    ext; simp
  have mass : Tendsto (fun i => weight M (post A E) i * s.unit m i) s.U.f (𝓝 a) := by
    refine hE.congr (fun i => ?_)
    rw [mul_comm]
    congr 1
    change _ = ∑ _ : Unit, (M.bench i).rank (E i)
    simp
  refine ⟨⟨⟨Approaches.const h.white.supports, ?_, ?_⟩, ?_, ?_, ?_⟩,h.white,mass⟩
  · exact use.symm ▸ h.allowed
  · filter_upwards [h.width] with i w j
    dsimp only
    rw [word_post]
    exact ⟨rfl,w⟩
  · exact use.symm ▸ (show s.Open A from ⟨h.spare,h.regular⟩)
  · filter_upwards [h.marked,h.gate] with i hi hg
    exact ⟨fun j => by rw [word_post]; exact hi.1, hi.2,hg⟩
  · exact ⟨a+1,mass.eventually (ge_mem_nhds (lt_add_one a))⟩

lemma spool (M : Machine I) (s : Station I) (m : I → Marker) {a : ℝ} (ha : 0 ≤ a) :
    ∃ E : Battery M, Tendsto (fun i => s.unit m i * (M.bench i).rank (E i)) s.U.f (𝓝 a) := by
  have p i : 0 < s.unit m i := (s.s i).unit_pos _
  choose E hE using fun i =>
    (M.bench i).has_rank (a / s.unit m i) (div_nonneg ha (p i).le)
  exact ⟨E, tendsto_const_nhds.congr fun i => by rw [hE,mul_div_cancel₀ _ (p i).ne']⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
