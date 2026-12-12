module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmProduct
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmBox
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor
import Mathlib.Order.Extension.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Testing locally and globally

Multiplicity product formula for box tests on irreducible admissible complex
representations of restricted products, also with simultaneous eigen constraints
at finitely many factors.

Filter each intertwining space by leading column; evaluation identifies each
graded piece with a slice (local subspace conditions throughout). Indeed the
upper inclusion follows by restricting each test to a fixed factor, while
conversely arbitrary leading columns in that slice lift by applying group
algebra elements in the different factors (chosen by density). We finish by
the dimension formula for slices.

Also, annihilation of a local test image implies annihilation of the box test
image.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

namespace Test
open Filter Module Function
open R (RP single)
open scoped MonoidAlgebra

/-! ### Leading columns -/

namespace Leading

variable {G : Type} [Group G] [TopologicalSpace G]
    (t : Test ℂ G) (π : Rep ℂ G) (s : Set (G × ℂ))
    {A : Type} [LinearOrder A] (w : t.IX → A)

def zeroOn (U : Set t.IX) : Submodule ℂ (t.Hom π) :=
  t.Eigen π s ⊓ ⨅ i ∈ U, (t.columnLinear π i).ker

lemma mem_zeroOn (U) (f) : f ∈ zeroOn t π s U ↔
    f ∈ t.Eigen π s ∧ ∀ i ∈ U, t.column f i = 0 := by
  simp [zeroOn]

/-- The range of evaluation at i on the eigenspace with all earlier columns zero. -/
def gr (i : t.IX) : Submodule ℂ π :=
  (zeroOn t π s {j | w j < w i}).map (t.columnLinear π i)

lemma mem_gr (i x) : x ∈ gr t π s w i ↔
    ∃ f : t.Hom π,
      (f ∈ t.Eigen π s ∧ ∀ j, w j < w i → t.column f j = 0) ∧ t.column f i = x := by
  simp [gr, Submodule.mem_map, mem_zeroOn]

lemma gr_finite (hp : π.IsAdm) (i) : Module.Finite ℂ (gr t π s w i) := by
  have := t.finiteHom hp
  unfold gr
  infer_instance

lemma dim (hp : π.IsAdm) (hw : Injective w) :
    finrank ℂ (t.Eigen π s) = ∑ i, finrank ℂ (gr t π s w i) := by
  have := t.finiteHom hp
  have aux (S : Finset t.IX) (hs : ∀ i ∈ S, ∀ j, w j < w i → j ∈ S) :
      finrank ℂ (t.Eigen π s) =
        (∑ i ∈ S, finrank ℂ (gr t π s w i)) + finrank ℂ (zeroOn t π s S) := by
    induction S using @Finset.induction_on_max _ (LinearOrder.lift' w hw) _ with
    | empty =>
      rw [Finset.sum_empty, zero_add, Finset.coe_empty,
        show zeroOn t π s ∅ = t.Eigen π s by ext; simp [mem_zeroOn]]
    | insert i S hi ih =>
      change ∀ j ∈ S, w j < w i at hi
      have hS : {j | w j < w i} = (S : Set t.IX) := by
        ext j
        refine ⟨fun (h : w j < w i) => ?_, hi j⟩
        exact (Finset.mem_insert.mp (hs i (by simp) j h)).resolve_left (ne_of_apply_ne w h.ne)
      have step := (t.columnLinear π i).finrank_map_add_finrank_inf_ker (zeroOn t π s S)
      rw [← step] at ih
      rw [Finset.sum_insert (fun h => lt_irrefl _ (hi i h)), add_comm (finrank ..) (∑ _ ∈ _, _),
        add_assoc, gr, hS, ih]

      · rw [Finset.coe_insert,
          show zeroOn t π s (insert i ↑S) = zeroOn t π s S ⊓ (t.columnLinear π i).ker by
            ext; simp [mem_zeroOn, and_comm, and_left_comm]]
      · intro j hj k hk
        change k ∈ (S : Set t.IX)
        rw [← hS]
        exact hk.trans (hi j hj)
  have hz : zeroOn t π s Set.univ = ⊥ := by
    refine le_bot_iff.mp fun f hf => ?_
    exact t.column_ext fun i => ((mem_zeroOn ..).mp hf).2 i trivial
  rw [aux Finset.univ (by simp), Finset.coe_univ, hz, finrank_bot, add_zero]

/-- A lift of the leading column, other columns obtained by the group algebra. -/
lemma lift [IsTopologicalGroup G] (hp : π.IsAI) (i : t.IX) :
    ∃ a : t.IX → ℂ[G], a i = 1 ∧ (∀ j, w j < w i → a j = 0) ∧
      ∀ x ∈ gr t π s w i, ∃ f ∈ t.Eigen π s,
        ∀ j, π.ρ.asAlgebraHom (a j) x = t.column f j := by
  let P := zeroOn t π s {j | w j < w i}
  let N := gr t π s w i
  let ev : P →ₗ[ℂ] N := (t.columnLinear π i).restrict (fun x hx => ⟨x, hx, rfl⟩)
  have : Module.Finite ℂ N := gr_finite t π s w hp.adm i
  obtain ⟨F, hF⟩ := ev.exists_rightInverse_of_surjective (by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩)
  have col (j : t.IX) :
      ∃ a : ℂ[G], (j = i → a = 1) ∧ (w j < w i → a = 0) ∧
        ∀ x : N, π.ρ.asAlgebraHom a x = t.column (F x).val j := by
    by_cases e : j = i
    · subst j
      refine ⟨1, fun _ => rfl, by simp, fun x => ?_⟩
      rw [map_one]
      exact congrArg Subtype.val (LinearMap.congr_fun hF x).symm
    by_cases h : w j < w i
    · refine ⟨0, by simp [e], fun _ => rfl, fun x => ?_⟩
      rw [map_zero, ((mem_zeroOn ..).mp (F x).2).2 j h]
      rfl
    obtain ⟨a, ha⟩ := hp.density N (t.columnLinear π j ∘ₗ P.subtype ∘ₗ F)
    exact ⟨a, by simp [e], by simp [h], ha⟩
  choose a hi hz hc using col
  refine ⟨a, hi i rfl, hz, fun x hx =>
    ⟨(F ⟨x, hx⟩).val, ((mem_zeroOn ..).mp (F ⟨x, hx⟩).2).1,
      fun j => hc j ⟨x, hx⟩⟩⟩

lemma gr_triv {K : Subgroup G} (co : K.IsCO) (i : Fin 1) :
    gr (triv ℂ co) π ∅ id i = π.Fixed K := by
  ext x
  rw [Subsingleton.elim i 0, mem_gr]
  constructor
  · rintro ⟨f, _, rfl⟩
    exact (trivHom co π f).property
  · intro hx
    exact ⟨(trivHom co π).symm ⟨x, hx⟩, ⟨by simp, fun j h =>
      (h.ne (Subsingleton.elim ..)).elim⟩, congrArg Subtype.val
        ((trivHom co π).apply_symm_apply ⟨x, hx⟩)⟩

end Leading

/-! ### Acting independently in different factors -/

private lemma op_comm {G : Type} [Group G] (σ : Rep ℂ G) (m : End ℂ σ)
    (h : ∀ g, Commute m (σ.ρ g)) (a) :
    Commute m (σ.ρ.asAlgebraHom a) := by
  let f : σ.Hom' σ := ⟨m, h⟩
  exact LinearMap.ext (f.map_asAlgebraHom a)

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}

private theorem liftTup (π : Rep.{0} ℂ (RP K)) {J : ι → Type} [DecidableEq ι]
    (u : ∀ i, J i) (a : ∀ i, J i → ℂ[G i])
    (ha : ∀ i, a i (u i) = 1) (he : ∀ᶠ i in cofinite, Nonempty (Unique (J i))) (x : π) :
    ∃ y : (∀ i, J i) → π,
      y u = x ∧
      ∀ i (v : ∀ i, J i), let τ := π.pull (single K i)
        ∃ g : τ.Hom' τ, ∀ j, y (update v i j) = τ.ρ.asAlgebraHom (a i j) (g x) := by
  let τ i := π.pull (single K i)
  let M (i) (j : J i) : End ℂ π := (τ i).ρ.asAlgebraHom (a i j)
  have mc (i k) (hne : i ≠ k) (j : J k) (g : G i) : Commute ((τ i).ρ g) (M k j) :=
    op_comm (τ k) (π.ρ (single K i g)) (fun g' => (R.single_commute K hne g g').map π.ρ) (a k j)
  let P (S : Finset ι) (v : ∀ i, J i) : End ℂ π :=
    S.noncommProd (fun i => M i (v i)) (fun i _ k _ h =>
      op_comm (τ k) (M i (v i)) (fun g => (mc k i h.symm _ g).symm) (a k (v k)))
  obtain ⟨s, hf, hs⟩ := hasBasis_cofinite.eventually_iff.mp he
  let S := hf.toFinset
  have mu (i) : M i (u i) = 1 := by unfold M; rw [ha, map_one]
  refine ⟨fun v => P S v x, ?_, ?_⟩
  · have : P S u = 1 := (S.noncommProd_eq_pow_card _ _ 1 (fun i _ => mu i)).trans (one_pow _)
    exact LinearMap.congr_fun this x
  intro i v _
  let t := S.erase i
  let f : (τ i).Hom' (τ i) := ⟨P t v, fun g =>
    (Finset.noncommProd_commute _ _ _ ((τ i).ρ g) (fun _ hk =>
      mc _ _ (Finset.mem_erase.mp hk).1.symm _ g)).symm⟩
  refine ⟨f, fun j => ?_⟩
  have hu : P t (update v i j) = P t v :=
    Finset.noncommProd_congr rfl (fun k hk => congrArg _ (update_of_ne (Finset.mem_erase.mp hk).1 ..)) _

  suffices P S (update v i j) = M i j * P t v from LinearMap.congr_fun this x
  rw [← hu]
  by_cases hi : i ∈ S
  · have hh : P S (update v i j) = M i (update v i j i) * P t (update v i j) :=
      (S.mul_noncommProd_erase hi _ _).symm
    rwa [update_self] at hh
  · obtain ⟨_⟩ := hs (x := i) (fun h => hi (hf.mem_toFinset.mpr h))
    rw [show t = S from Finset.erase_eq_of_notMem hi, Subsingleton.elim j (u i), mu, one_mul]

variable [∀ i, TopologicalSpace (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))]
    {π : Rep.{0} ℂ (RP K)} {σ : ∀ i, Rep.{0} ℂ (G i)}
    {T : ∀ i, Test ℂ (G i)} (h : Standard K T)
    (s : ∀ i, Set (G i × ℂ))

/-! ### Leading columns are slices -/

section
open Leading

private theorem gr_le (u : ∀ i, (T i).IX) :
    gr (box K T h) π (singleConstraints K s) (toLinearExtension ∘ boxIX h) ((boxIX h).symm u) ≤
    π.slice σ (fun i => gr (T i) (σ i) (s i) id (u i)) := by
  classical
  intro x hx
  obtain ⟨f, ⟨hf, hz⟩, rfl⟩ := (mem_gr ..).mp hx
  rw [Rep.mem_slice]
  intro i F
  refine (mem_gr ..).mpr ⟨(T i).homMap F (slice h f i u),
    ⟨(T i).homMap_eigen F (slice_eigen h hf i u), fun j hj => ?_⟩, ?_⟩
  · change F ((T i).column _ _) = 0
    rw [column_slice, hz, map_zero]
    simp only [comp_apply, Equiv.apply_symm_apply]
    exact (toLinearExtension.monotone.strictMono_of_injective (fun _ _ => id))
      (lt_of_le_of_ne (update_le_iff.mpr ⟨hj.le, fun _ _ => le_rfl⟩)
        (fun e => hj.ne (update_eq_self_iff.mp e)))
  · change F ((T i).column _ _) = _
    rw [column_slice, update_eq_self_iff.mpr rfl]

private theorem eigen_cols {A : Type} [Group A] [TopologicalSpace A] {τ ν : Rep.{0} ℂ A}
    (t : Test ℂ A) (s : Set (A × ℂ))
    (sep : ∀ x y, (∀ f : τ.Hom' ν, f x = f y) → x = y)
    (x : t.IX → τ)
    (hx : ∀ f : τ.Hom' ν, ∃ g ∈ t.Eigen ν s, ∀ j, f (x j) = t.column g j) :
    ∃ g ∈ t.Eigen τ s, t.column g = x := by
  obtain ⟨g, rfl⟩ := (t.areColumns_iff x).mp (by
    intro z j
    refine sep _ _ fun f => ?_
    obtain ⟨g, -, hg⟩ := hx f
    rw [f.isIntertwining, map_sum]
    simp_rw [map_smul, hg]
    exact t.ρ_column g z j)
  refine ⟨g, (t.mem_Eigen_iff ..).mpr fun z hz j => sep _ _ (fun f => ?_), rfl⟩
  obtain ⟨g', he, hg⟩ := hx f
  rw [f.isIntertwining, map_smul, hg]
  exact he z hz _

private theorem gr_eq [∀ i, IsTopologicalGroup (G i)] (hp : π.IsSmooth)
    (hf : ∀ i, π.HasFactor (single K i) (σ i))
    (u : ∀ i, (T i).IX) :
    gr (box K T h) π (singleConstraints K s) (toLinearExtension ∘ boxIX h) ((boxIX h).symm u) =
    π.slice σ (fun i => gr (T i) (σ i) (s i) id (u i)) := by
  classical
  refine le_antisymm (gr_le h s u) ?_
  intro x hx
  rw [Rep.mem_slice] at hx
  choose a ha hz hl using fun i =>
    Leading.lift (T i) (σ i) (s i) id (hf i).ai (u i)
  obtain ⟨y, hy, hycol⟩ := liftTup π u a ha (h.n.mono fun _ hi => std_unique _ hi) x
  have hc (i v) : ∃ f ∈ (T i).Eigen (π.pull (single K i)) (s i),
      (T i).column f = fun j => y (update v i j) := by
    refine eigen_cols _ _ (fun _ _ => (hf i).ext) _ ?_
    intro F
    obtain ⟨g, hg⟩ := hycol i v
    obtain ⟨f, hf', he⟩ := hl i _ (hx i (F.comp g))
    refine ⟨f, hf', fun j => ?_⟩
    rw [hg, F.map_asAlgebraHom]
    exact he j
  obtain ⟨f, hcol⟩ := ((box K T h).areColumns_iff (π := π) (y ∘ boxIX h)).mp
    (box_areColumns h hp (by
      intro i v
      simp only [comp_apply, Equiv.apply_symm_apply]
      obtain ⟨f, -, he⟩ := hc i v
      exact ((T i).areColumns_iff _).mpr ⟨f, he⟩))
  refine (mem_gr ..).mpr ⟨f, ⟨(box_eigen_iff ..).mpr (fun i v => ?_), fun b hb => ?_⟩, ?_⟩
  · obtain ⟨g, hg, he⟩ := hc i v
    have eq : slice h f i v = g :=
      (T i).column_ext fun j => by
        rw [column_slice, hcol, comp_apply, Equiv.apply_symm_apply, he]
    rwa [eq]
  · simp only [comp_apply, Equiv.apply_symm_apply] at hb
    have hn : ¬ ∀ i, u i ≤ boxIX h b i := fun e => hb.not_ge (toLinearExtension.monotone e)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    obtain ⟨g, hg⟩ := hycol i (boxIX h b)
    specialize hg (boxIX h b i)
    rw [update_eq_self_iff.mpr rfl, hz _ _ (lt_of_not_ge hi), map_zero] at hg
    exact (congrFun hcol b).trans hg
  · rw [hcol, comp_apply, Equiv.apply_symm_apply, hy]

end

section

open Leading

variable [ProductTheory]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
    (hK : ∀ i, (K i).IsCO) (hp : π.IsAI)
    (hf : ∀ i, π.HasFactor (single K i) (σ i))

include hK hp hf

theorem box_eigen_dim
    (hs : ∀ᶠ i in cofinite, s i = ∅) :
    finrank ℂ ((box K T h).Eigen π (singleConstraints K s)) =
      ∏ᶠ i, finrank ℂ ((T i).Eigen (σ i) (s i)) := by
  let := Fintype.ofEquiv _ (boxIX h)
  have he : ∀ᶠ i in cofinite, ∀ j,
      gr (T i) (σ i) (s i) id j = (σ i).Fixed (K i) := by
    filter_upwards [(standard_iff hK).mp h, hs] with i hi hs
    rw [hi, hs]
    exact gr_triv _ _
  rw [dim _ _ _ (toLinearExtension ∘ boxIX h) hp.adm (boxIX h).injective,
    finprod_congr (fun i => dim _ _ _ id (hf i).ai.adm injective_id),
    finprod_sum, ← (boxIX h).symm.sum_comp]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [gr_eq h s hp.smooth hf]
    exact (hp.slice_dim hK hf (fun i => gr_finite _ _ _ _ (hf i).ai.adm _)
      (he.mono (fun _ hi => hi _))).2
  · filter_upwards [he, h.n, hp.eventually_spherical_line hK hf] with i he hn hs
    exact ⟨std_unique _ hn, fun j => by rw [he, hs]⟩

omit [Fact (∀ i, IsOpen (K i : Set (G i)))] in
include h in
theorem eventually_mult_one :
    ∀ᶠ i in cofinite, (T i).mult (σ i) = 1 := by
  filter_upwards [(standard_iff hK).mp h, hp.eventually_spherical_line hK hf] with i hi he
  rw [hi, mult_triv, he]

omit [Fact (∀ i, IsOpen (K i : Set (G i)))] in
include h in
theorem eventually_eigen_dim_one (hs : ∀ᶠ i in cofinite, s i = ∅) :
    ∀ᶠ i in cofinite, finrank ℂ ((T i).Eigen (σ i) (s i)) = 1 := by
  filter_upwards [hs, eventually_mult_one h hK hp hf] with i hs he
  rw [hs, eigen_empty, finrank_top]
  exact he

theorem box_mult :
    (box K T h).mult π = ∏ᶠ i, (T i).mult (σ i) := by
  have he : singleConstraints K (R := ℂ) (fun _ => ∅) = ∅ := by simp [singleConstraints]
  have hd := box_eigen_dim h (fun _ => ∅) hK hp hf (.of_forall fun _ => rfl)
  rw [he, eigen_empty, finrank_top] at hd
  exact hd.trans (finprod_congr fun i => by rw [eigen_empty, finrank_top]; rfl)

theorem box_mult_pos :
    0 < (box K T h).mult π ↔ ∀ i, 0 < (T i).mult (σ i) := by
  rw [box_mult h hK hp hf]
  simp only [Nat.pos_iff_ne_zero]
  exact ⟨fun hn i e => hn (finprod_eq_zero _ i e
    (eventually_cofinite.mp (eventually_mult_one h hK hp hf))), finprod_ne_zero⟩

end

/-! ### Annihilators -/

section

variable {i : ι} {ν : Rep.{0} ℂ (G i)}

/-- Any global column projects to a local column. -/
lemma box_column_local_eigen
    (F : (π.pull (single K i)).Hom' ν) (f : (box K T h).Hom π)
    (hf : f ∈ (box K T h).Eigen π (singleConstraints K s)) (b) :
    ∃ g ∈ (T i).Eigen ν (s i),
      F ((box K T h).column f b) = (T i).column g (boxIX h b i) := by
  classical
  let u := boxIX h b
  refine ⟨(T i).homMap F (slice h f i u),
    (T i).homMap_eigen F (slice_eigen h hf i u), ?_⟩
  change _ = F ((T i).column (slice h f i u) (u i))
  unfold u
  rw [column_slice, update_eq_self_iff.mpr rfl, Equiv.symm_apply_apply]

lemma box_column_local (F : (π.pull (single K i)).Hom' ν) (f : (box K T h).Hom π) (b) :
    ∃ g : (T i).Hom ν, F ((box K T h).column f b) = (T i).column g (boxIX h b i) := by
  obtain ⟨g, -, hg⟩ := box_column_local_eigen h (fun _ => ∅) F f
    (by simp [singleConstraints]) b
  exact ⟨g, hg⟩

variable (hfct : π.HasFactor (single K i) ν)

include hfct

lemma box_kill_eigen (a : ℂ[G i])
    (ha : ∀ g ∈ (T i).Eigen ν (s i), ∀ v, ν.ρ.asAlgebraHom a (g v) = 0)
    (f : (box K T h).Hom π)
    (hf : f ∈ (box K T h).Eigen π (singleConstraints K s)) (v) :
    π.ρ.asAlgebraHom (a.mapDomain (single K i)) (f v) = 0 := by
  rw [← Rep.asAlgebraHom_pull, (box K T h).eval_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [map_smul]
  refine smul_eq_zero_of_right _ ((hfct.asAlgebraHom_eq_zero_iff ..).mpr fun F => ?_)
  obtain ⟨g, hg, he⟩ := box_column_local_eigen h s F f hf b
  rw [he]
  exact ha g hg _

lemma box_kill (a : ℂ[G i])
    (ha : ∀ (g : (T i).Hom ν), ∀ v, ν.ρ.asAlgebraHom a (g v) = 0)
    (f : (box K T h).Hom π) (v) :
    π.ρ.asAlgebraHom (a.mapDomain (single K i)) (f v) = 0 :=
  box_kill_eigen h (fun _ => ∅) hfct a (fun g _ => ha g) f (by simp [singleConstraints]) v

end

end Test
end OAI.NumberTheory.Transcendence.Modularity
