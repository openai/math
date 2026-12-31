module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice.IceSite
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.FrostProof
import OAI.NumberTheory.Langlands.CubeChart.CubeLayers

/-!
# Icing: geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice

open Topology.Langlands

open FieldSetup Scope Quake MGL EN Real Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}


variable [HaveLocale]

private lemma tracks {X : SeedPatch q s} {g h x y}
    (hx : Holds X g x) (hy : Holds X h y) : x.Tracks (g⁻¹ * h) y := by
  intro w
  rw [Site.window_mul]
  apply Site.Common.window
  constructor
  · let := l.action
    have e : l.view x.label (g⁻¹*h,1) = l.geometry.shift x.label (g⁻¹*h) := by
      change l.geometry.blur (MulOpposite.op 1 • _) 1 = _
      rw [l.geometry_OK.blur_one,MulOpposite.op_one,one_smul]
    exact e.trans (hy.offset hx).symm
  · rw [Site.window_degree _ _ rfl]
    have ex := hx.matchAt.common.2
    have ey := hy.matchAt.common.2
    rw [Site.window_one] at ex ey
    rw [ex,ey,Site.plate_degree,Site.plate_degree]
    rfl

private lemma slide {X Y : SeedPatch q s} {g h x y}
    (hx : Holds X g x) (hy : Holds Y h y) {w} (hw : x.MatchAt y w) :
    (X.mark g).MatchAt (Y.mark h) w := by
  simpa using (hx.matchAt.symm.trans hw).trans hy.matchAt

variable [HaveTrajectory] {τ : Type} {P : τ → SeedPatch q s}
  {U : Set l.J} {V : Set (Offset S.n F)} {J : Set (AutoSpace S.n F)}

private lemma small
    {m : Micro} {M : Bool} {r mesh : ℝ} {L : ℕ} {B W : Set (Offset S.n F)}
    (hu : 1 ∈ U) (hr : 0 ≤ r) (hm : 3*r ≤ m.coldSide)
    (hs : l.SharpShadows J U W r)
    (hl : S.chart.Layers B L mesh (3*r))
    (hv : S.chart.cube r ⊆ V)
    (label : ∀ i g, g ∈ (P i).mask → (P i).root.addr g ∈ J)
    (span : ∀ i g h, g ∈ (P i).mask → h ∈ (P i).mask → g⁻¹*h ∈ B ∩ W)
    (hp : Pairwise (fun i j ↦ (P i).Apart (P j) V))
    (many : M = true ∨ Subsingleton τ) :
    Grounds U r mesh L J m M P := by
  have sep {i g h x y} (hx : Holds (P i) g x) (hy : Holds (P i) h y)
      (gap : g⁻¹*h ∉ S.chart.cube (3*r)) : Shield U r x y := by
    have e := hs (hx.label ▸ label _ _ hx.mem) _
      (span _ _ _ hx.mem hy.mem).2 gap (tracks hx hy)
    exact ⟨fun sh => e y sh (shadow_self hu hr y),e⟩
  refine ⟨label, ?_, ?_⟩
  · intro i I A y g ho
    obtain ⟨Z,hcover,hsep⟩ := hl (fun k : A => g k) (fun j k =>
      (span _ _ _ (ho _ j.prop).mem (ho _ k.prop).mem).1)
    refine ⟨fun k => Subtype.val '' Z k, ?_, ?_, ?_⟩
    · rintro k _ ⟨j,_,rfl⟩; exact j.prop
    · intro j hj
      obtain ⟨k,n,hn,hh⟩ := hcover ⟨j,hj⟩
      exact ⟨k,n,⟨n,hn,rfl⟩,hh⟩
    · rintro k _ ⟨j,hj,rfl⟩ _ ⟨n,hn,rfl⟩ hne
      exact sep (ho _ j.prop) (ho _ n.prop)
        (hsep k hj hn (fun e => hne (congrArg _ e)))
  · intro i j g h x y hx hy diff w hw hc eqn
    by_cases e : i = j
    · subst j
      exact False.elim ((sep hy hx (fun a => diff ⟨rfl,S.chart.cube_mono hm a⟩)).2
        y (shadow_self hu hr y) ⟨w,hw,hc,eqn⟩)
    refine ⟨many.resolve_right (fun h => e (h.allEq ..)), fun hs => ?_⟩
    have t := slide hx hy (w := w) ⟨eqn.1,hs⟩
    exact hp e _ hx.mem _ hy.mem w (hv hc) t.common t.2

omit [HaveLocale] [HaveTrajectory] in
private lemma lim {b : ℝ} (hb : 0 < b) :
    Tendsto (fun m => b * m.rowScale true) (comap Micro.M atTop) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using (Micro.scale_lim.mono_right nhdsWithin_le_nhds).const_mul b,
    Eventually.of_forall fun m => mul_pos hb (m.rowScale_pos _)⟩

omit [HaveLocale] in
private lemma near {b : ℝ} (hb : 0 < b) (hV : V ∈ 𝓝 1) :
    ∀ᶠ m in comap Micro.M atTop, S.chart.cube (b * m.rowScale true) ⊆ V :=
  (((lim hb).mono_right nhdsWithin_le_nhds).eventually
    (S.okLie.chart_ok.near_cube (eventually_mem_set.mpr hV))).mono fun _ e _ a => e _ a

lemma local_scene (hu : 1 ∈ U) (hU : IsCompact U) :
    ∃ hood : ℕ → Set (Offset S.n F), (∀ r, hood r ∈ 𝓝 1) ∧
    ∀ big > 0, ∀ b > 0, ∃ L : ℕ,
    ∀ n r, ∀ V ∈ 𝓝 (1 : Offset S.n F),
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {q : l.Quake} {s} {τ : Type} (P : τ → SeedPatch q s),
        (∀ i, (P i).Sheltered n r (hood r)) →
        Pairwise (fun i j ↦ (P i).Apart (P j) V) →
        ∀ M, M = true ∨ Subsingleton τ →
          Grounds U (big * m.rowScale true) (4 * (b * m.rowScale true))
            L (S.levels r) m M P := by
  obtain ⟨B,hB,lay⟩ := S.okLie.chart_ok.layers
  choose W hW sharp using fun r => l.sharpShadows (S.levels.isCompact r) hU
  refine ⟨fun r => B ∩ W r, fun r => inter_mem hB (hW r), ?_⟩
  intro big hb b h
  obtain ⟨L,_,large⟩ := lay (4*b) (by positivity) (3*big) (by positivity)
  refine ⟨L, ?_⟩
  intro n r V hV
  filter_upwards [(lim hb).eventually (sharp r),
    Micro.scale_lim.eventually large, Micro.scale_cold (3*big) (by positivity),
    near hb hV] with m hs hl hm hv
  intro q s τ P hP hp M many
  rw [mul_assoc] at hm
  rw [mul_assoc,mul_assoc] at hl
  exact small hu (mul_pos hb (m.rowScale_pos _)).le hm hs hl hv (fun i => (hP i).level)
    (fun i => (hP i).span) hp many

omit [HaveLocale] [HaveTrajectory] in
private lemma large_layers
    {P : SeedPatch q s} {r mesh} {L} {V : Set (Offset S.n F)} (hV : 1 ∈ V) (hs :
    ∀ A ⊆ closure (P.mask : Set (Offset S.n F)),
      ∃ Z : Fin L → _, Stencil P.footing U V mesh r A Z) :
    Layers U r mesh L P := by
  intro I A y g ho
  obtain ⟨Z,h⟩ := hs (g '' A) (by
    rintro _ ⟨i,hi,rfl⟩
    exact subset_closure (ho _ hi).mem)
  choose f hf e using fun k (z : Z k) => h.sub k z.prop
  refine ⟨fun k => Set.range (f k), ?_, ?_, ?_⟩
  · rintro k _ ⟨z,rfl⟩; exact hf ..
  · intro i hi
    obtain ⟨k,z,hz,gap⟩ := h.cover _ ⟨_,hi,rfl⟩
    refine ⟨k, f k ⟨z,hz⟩, Set.mem_range_self _, ?_⟩
    rw [e]
    exact gap
  · have lab (k) (z : Z k) : (y (f k z)).label = P.root.addr z :=
      (ho _ (hf k z)).label.trans (congrArg _ (e k z))
    rintro k _ ⟨z,rfl⟩ _ ⟨w,rfl⟩ hd
    exact h.separate (g := z) (g' := w) hV (fun a => hd (congrArg _ a))
      (by rw [one_mul]; exact lab k z)
      (by rw [one_mul]; exact lab k w)

open scoped Pointwise

omit [HaveLocale] in
private lemma inv_small {b : ℝ} (hb : 0 < b) :
    ∀ᶠ m in comap Micro.M atTop,
      (S.chart.cube (b * m.rowScale true))⁻¹ ⊆ S.chart.cube m.coldSide := by
  obtain ⟨C, hC, inv⟩ := S.okLie.chart_ok.inv_cube
  have t := (lim hb).mono_right nhdsWithin_le_nhds
  filter_upwards [Micro.scale_cold (2*b) (by positivity), t.eventually inv,
    t.eventually (ge_mem_nhds (one_div_pos.mpr hC))] with m hm hi he
  refine hi.trans (S.chart.cube_mono (le_trans ?_ hm))
  have hc : C * (b * m.rowScale true) ≤ 1 := (le_div_iff₀' hC).mp he
  linarith [mul_le_mul_of_nonneg_right hc (mul_pos hb (m.rowScale_pos true)).le]

lemma full_scene (hu : 1 ∈ U) (hU : IsCompact U) {K : Subgroup l.J} (hK : IsCO K)
    {big b : ℝ} (hb : 0 < big) (h : 0 < b) :
    ∃ L : ℕ, ∀ V ∈ 𝓝 (1 : Offset S.n F), ∀ T : Finset l.geometry.Foot,
    ∃ J, IsCompact J ∧ ∀ᶠ m in comap Micro.M atTop,
      ∀ {q : l.Quake} {s} {τ : Type} (P : τ → SeedPatch q s),
        (∀ i, (P i).footing ∈ T) → (∀ i, l.Reads K (P i).footing) →
        SeedPatch.Distinct P V →
        Grounds U (big * m.rowScale true) (4 * (b * m.rowScale true)) L J m true P := by
  obtain ⟨L,-,hs⟩ := snow_stencil hK hu hU (show 0 < 4*b by positivity) hb
  refine ⟨L, ?_⟩
  intro V hV T
  refine ⟨⋃ X : T, footprint X.val {1},
    isCompact_iUnion fun _ => footprint_compact _ isCompact_singleton, ?_⟩
  choose W hw _ hs using fun X : {X : T // l.Reads K X.val} => hs X.prop
  filter_upwards [near hb hV, inv_small (S := S) hb, eventually_all.mpr hs] with m hv hi hl
  intro q s τ P ht hr hp
  constructor
  · intro i g hg
    exact Set.mem_iUnion.mpr ⟨⟨_,ht i⟩, g, ⟨1,rfl,g,subset_closure hg,one_mul _⟩, rfl⟩
  · intro i
    rw [← mul_assoc]
    apply large_layers (mem_of_mem_nhds (hw ⟨⟨_,ht i⟩,hr i⟩))
    intro A hA
    obtain ⟨Z,hz,-⟩ := hl ⟨⟨_,ht i⟩,hr i⟩ A hA
    exact ⟨Z,hz⟩
  · intro i j g h x y hx hy diff w _ hw eqn
    refine ⟨rfl, fun hs => ?_⟩
    have t := slide hx hy (w := w) ⟨eqn.1,hs⟩
    obtain ⟨e,rfl⟩ := hp _ _ hx.mem _ _ hy.mem w (hv hw) t.common t.2
    refine diff ⟨e.symm, hi ?_⟩
    simpa

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice
