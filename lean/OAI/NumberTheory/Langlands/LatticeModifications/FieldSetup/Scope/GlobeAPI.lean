module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Average
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Reception
import OAI.NumberTheory.Langlands.Plaque.Geo.Dust
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Landing across dust

Tameness extends from ordinary to globe plaques. Given a root, get the
charts over its closure. Restrict packets back to the root. Poster
footprints are unchanged, still using ordinary Borel masks. We won't
incur any additional exception cost, if we also test closures of the
root, its complement, and both outcomes of all desired tests.

Indeed, suppose a packet pure for these coarse tests has selected
labels on both sides of a desired test. All selected labels must then
lie in its frontier, null. Since they include the footprint, that
poster must have area zero.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
open MGL Wall _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p) (B : Type) [Fintype B] [DecidableEq B]

local notation "G" => l.geometry.pi B
local notation "D" => B → AutoSpace S.n F

namespace Globe

open Campaign MulOpposite Set

attribute [local instance] action jointAct

variable {l B} [HaveLocale]

local notation "L" => ordinary l B
local notation "Pack" => Packet D (Poster l B)

private lemma area_zero {p : Pack} (hp : (L).Prime p)
    {s} (hs : (G).Large s) (null : (G).μ s = 0) (sub : p.sel ⊆ s) :
    p.foot.area = 0 := by
  let d := fun i => (p.foot i).base
  let w := univ.pi fun i => ((p.foot i).mask : Set (Offset S.n F))
  have mw : MeasurableSet w :=
    (measurableSet_pi (to_countable _)).mpr (.inl fun i _ => (p.foot i).mask.measurableSet)
  have null' : (G).ν w = 0 := by
    apply (l.joint_ok B).mask_null hs null d mw
    intro h hh
    obtain ⟨x, hx, e⟩ := hp ((G).shift d h) fun i => ⟨h i, hh i trivial, rfl⟩
    rw [← e]
    exact sub hx
  let := l.geometry_OK.isHaarMeasure
  have eq : p.foot.area = ((G).ν w).toReal := by
    change _ = ((Measure.pi fun _ => l.geometry.ν) (univ.pi _)).toReal
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  rw [eq, null', ENNReal.toReal_zero]

variable (g : l.Globe B)

private lemma trials (t : Finset (Set D)) (ht : ∀ s ∈ t, s ∈ g.plaques.large) :
    ∃ u, (∀ s ∈ u, s ∈ (G).plaques.large) ∧
      ∀ p : Pack, (L).Pure u p → p.foot.area ≠ 0 → (L).Pure t p := by
  classical
  let ok := l.joint_ok B
  let v := t ∪ t.image (·ᶜ)
  have hv : ∀ s ∈ v, s ∈ g.plaques.large := by
    intro s hs
    rcases Finset.mem_union.mp hs with h|h
    · exact ht s h
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      exact g.plaques.alg.compl_mem (ht _ hr)
  have cl s (h : s ∈ v) := g.sandwich.large_closure ok (hv s h)
  refine ⟨v.image closure, ?_, ?_⟩
  · intro s h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    exact (ok.matches.large _).mpr (cl _ hr)
  intro p h ne
  refine ⟨h.1, fun s hs => ?_⟩
  have both : s ∈ v := Finset.mem_union_left _ hs
  have other : sᶜ ∈ v := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
  have dust : (G).Large (frontier s) := by
    rw [frontier_eq_closure_inter_closure]
    exact (cl s both).inter (cl sᶜ other)
  have imp x (hx : x ∈ p.sel) y (hy : y ∈ p.sel) (hx' : x ∈ s) : y ∈ s := by
    by_contra hy'
    apply ne
    apply area_zero h.1 dust (g.sandwich.null (ht s hs))
    rw [frontier_eq_closure_inter_closure]
    exact fun z hz =>
      ⟨(h.2 _ (Finset.mem_image_of_mem closure both) x hx z hz).mp (subset_closure hx'),
       (h.2 _ (Finset.mem_image_of_mem closure other) y hy z hz).mp (subset_closure hy')⟩
  exact fun x hx y hy => ⟨imp x hx y hy, imp y hy x hx⟩

section

omit [HaveLocale]
variable {α β : Type} (e : β ↪ α) {f : α → ℝ} {h : ℝ}

private lemma cut_budget (hf : Budget f h) : Budget (fun b => f (e b)) h := fun s => by
  rw [← Finset.sum_map]
  exact hf _

private lemma cut_exceptions {m : α → Prop} {n : β → Prop} (hf : Exceptions f m h)
    (step : ∀ b, m (e b) → f (e b) ≠ 0 → n b) :
    Exceptions (fun b => f (e b)) n h := by
  classical
  intro s hs
  rw [← Finset.sum_map, ← Finset.sum_filter_of_ne (p := fun i => ¬ m i)]
  · exact hf _ fun _ hi => (Finset.mem_filter.mp hi).2
  · intro i hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hi
    exact fun ne h => hs b hb (step b h ne)

end

public lemma tame [HaveLandings] :
    (L).Tame (fun r : PlaqueRoot g.plaques =>
      (G).μ.real r.S / (G).vol.real ↑r.K) := by
  classical
  intro Ω hΩ t ht r ε hε
  obtain ⟨u, hu, treat⟩ := g.trials (insert r.S t)
    (by
      intro s h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact r.large
      · exact ht s h)
  let ok := l.joint_ok B
  let c : PlaqueRoot (G).plaques :=
    { r with
      S := closure r.S
      large := (ok.matches.large _).mpr (g.sandwich.large_closure ok r.large)
      fixed := fun j hj => ok.closure_eq (r.fixed j hj) }
  obtain ⟨M, -, honor, charts, budget, bills⟩ :=
    HaveLandings.ordinary_tame l B Ω hΩ u hu c ε hε
  have mass : (G).μ.real c.S = (G).μ.real r.S :=
    congrArg ENNReal.toReal (measure_closure_of_null_frontier (g.sandwich.null r.large))
  simp only [mass] at budget
  let cut i := { M i with sel := (M i).sel ∩ r.S }
  let keep i := (cut i).sel.Nonempty
  let N : Manifest Pack := { Id := Subtype keep, atId := fun b => cut b.val }
  let e : N.Id ↪ M.Id := .subtype keep
  refine ⟨N, fun b => ⟨inter_subset_right, b.property⟩, ?_, ?_,
    cut_budget e budget, cut_exceptions e bills ?_⟩
  · rintro ⟨i, _⟩
    obtain ⟨⟨⟨sub, K, hk, maps⟩, loc⟩, thin⟩ := honor i
    exact ⟨⟨⟨fun _ h => sub h.1, K, hk, fun _ h => maps h.1⟩, fun d h => loc d h.1⟩, thin⟩
  · intro s hs
    obtain ⟨p, hp⟩ := charts s hs
    refine ⟨p.subtype keep, fun z hz => ?_⟩
    obtain ⟨k, hk, i, hi, hit⟩ := hp z ⟨hz.1, subset_closure hz.2⟩
    have yes : op k • z ∈ (cut i).sel := ⟨hit, (Set.ext_iff.mp (r.fixed k hk) z).mpr hz.2⟩
    exact ⟨k, hk, ⟨i, _, yes⟩, Finset.mem_subtype.mpr hi, yes⟩
  · rintro ⟨i, hi⟩ pure ne
    obtain ⟨z, hz, hz'⟩ := hi
    obtain ⟨prime, passed⟩ := treat (M i) pure ne
    have sub : (M i).sel ⊆ r.S := fun x hx =>
      (passed _ (Finset.mem_insert_self ..) z hz x hx).mp hz'
    have eq : cut i = M i := by
      unfold cut
      rw [inter_eq_left.mpr sub]
    change (L).Pure t (cut i)
    rw [eq]
    exact ⟨prime, fun s hs => passed s (Finset.mem_insert_of_mem hs)⟩

end Globe
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
