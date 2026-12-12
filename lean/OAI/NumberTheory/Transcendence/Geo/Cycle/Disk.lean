module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Purity
import OAI.NumberTheory.Transcendence.Geo.Betti.Normal
import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise
import OAI.NumberTheory.Transcendence.Geo.Betti.Triple

/-!
# Conservation on a disk

Consider maps from an open disk in ℂ^a, varying continuously, pulling
back a class supported on T. Assume a fixed smaller concentric sphere
avoids T throughout. If

* at the start one hits T just at the origin;
* at the end one hits T at m points, all inside the smaller sphere,
  and one's class pulls back to θ of this finite set;

then at the start the pullback is m times θ of the origin.

The standard conservation argument: work relative to the sphere.
We include the proof that θ for a finite set is the sum.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace OAI.NumberTheory.Transcendence.Betti

section

variable {X Y P : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  {R : Type} [Ring R] {i : ℤ} {s : Set X} {t : Set Y}

private lemma relId (R : Type) [Ring R] (i : ℤ) (X : Type) [TopologicalSpace X] :
    Subsingleton (relCohom R (ContinuousMap.id X) i) := by
  have h := exact_relPull_relPull R (.id X) (.id X) (.id X) rfl i
  rw [relPullH_id] at h
  exact ⟨fun x y => sub_eq_zero.mp ((h (x - y)).mpr ⟨_,rfl⟩)⟩

lemma subH_univ_singleton : Subsingleton (subH R (univ : Set X) i) := by
  have := relId R i X
  exact (subEquiv R (.id X) univ .id (range_id) i).injective.subsingleton

lemma subPull_zero_of_range (f : C(X,Y)) (h : MapsTo f s t) (hf : range f ⊆ t)
    (x : subH R t i) :
    subPull R f h i x = 0 := by
  have h' : MapsTo f univ t := fun _ _ => hf (mem_range_self _)
  rw [← subForget_subPull R (subset_univ s) f h',
    subH_univ_singleton.allEq (subPull R f h' i x) 0, map_zero]

lemma subPull_homotopy [ContractibleSpace P] (f : C(X × P, Y))
    (h : MapsTo f ((ContinuousMap.fst : C(X × P, X)) ⁻¹' s) t)
    (g g' : C(X,Y)) (hg : MapsTo g s t) (hg' : MapsTo g' s t)
    (p p' : P) (e : ∀ x, g x = f (x,p)) (e' : ∀ x, g' x = f (x,p'))
    (c : subH R t i) : subPull R g hg i c = subPull R g' hg' i c := by
  obtain ⟨d,hd⟩ := (subPull_bijective_triv R .fst (Homeomorph.refl (X × P))
    (fun _ => rfl) s i).surjective (subPull R f h i c)
  have aux (p : P) (g : C(X,Y)) (hg : MapsTo g s t) (e : ∀ x, g x = f (x,p)) :
      subPull R g hg i c = d := by
    let j : C(X, X × P) := (ContinuousMap.id X).prodMk (.const _ p)
    have hj : MapsTo j s ((ContinuousMap.fst : C(X × P, X)) ⁻¹' s) := fun _ => id
    have he : g = f.comp j := ContinuousMap.ext e
    subst g
    rw [← subPull_comp_apply R j hj f h, ← hd, subPull_comp_apply]
    exact DFunLike.congr_fun (subPull_id R s i) d
  exact (aux p g hg e).trans (aux p' g' hg' e').symm

end

open Analytic

variable {X : Type} [TopologicalSpace X] {a : ℕ}

/-- Finite support built out of singleton supports. -/
lemma PureSupport.of_finite_singleton [Plots X] {S : Set X}
    (hreg : BettiRegular X) (hf : S.Finite)
    (h : ∀ x ∈ S, PureSupport a ({x} : Set X)) :
    PureSupport a S := by
  have := hreg.t2
  have : Finite S := hf
  refine ⟨hreg, .discrete, hf.isClosed, fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := (h x hx).normal x rfl
  refine ⟨z, hz.congr_support ?_⟩
  have ho := (hf.sdiff (t := {x})).isClosed.isOpen_compl
  filter_upwards [ho.mem_nhds (show x ∈ (S \ {x})ᶜ from fun hy => hy.2 rfl)] with y hy
  apply propext
  exact ⟨fun e => (show y = x from e).symm ▸ hx, fun hy' => by
    by_contra h; exact hy ⟨hy',h⟩⟩

variable (R : Type) [CommRing R]

lemma theta_finite [ThetaPurity] [Plots X] {S : Set X} [Fintype S]
    (hreg : BettiRegular X) (h : ∀ x ∈ S, PureSupport a ({x} : Set X)) :
    theta R a S =
      ∑ x : S, subForget R (compl_subset_compl.mpr
        (singleton_subset_iff.mpr x.property)) _ (theta R a {x.val}) := by
  have := hreg.t2
  have hf : S.Finite := S.toFinite
  have hs := PureSupport.of_finite_singleton hreg hf h
  apply ThetaPurity.detected hs
  intro x hx
  let U := (S \ {x})ᶜ
  have hU : IsOpen U := (hf.sdiff (t := {x})).isClosed.isOpen_compl
  have ex : subVal U ⁻¹' {x} = subVal U ⁻¹' S := by
    apply Subset.antisymm (preimage_mono (singleton_subset_iff.mpr hx))
    intro y hy
    by_contra h
    exact y.property ⟨hy,h⟩
  refine ⟨U, hU, fun hy => hy.2 rfl, ?_⟩
  rw [map_sum, Fintype.sum_eq_single ⟨x,hx⟩]
  · rw [subPull_subForget]
    have hg := (hs.subtype hU).subPull_theta R hs (hs.normal.transverse_subVal hU)
    have hg' := (hs.subtype hU).subPull_theta R (h x hx)
      ((h x hx).normal.transverse ex fun y _ => .subtype_val (hU.mem_nhds y.2))
    exact hg.trans hg'.symm
  · intro y hy
    rw [subPull_subForget]
    apply subPull_zero_of_range
    rintro _ ⟨z,rfl⟩ (e : z.val = y.val)
    exact z.property (e.symm ▸ (show y.val ∈ S \ {x} from
      ⟨y.2, fun hz => hy (Subtype.ext hz)⟩))

namespace Conservation

abbrev Disk (a : ℕ) (r : ℝ) := Metric.ball (0 : Cn a) r

variable {r : ℝ}

def circle (a : ℕ) (r : ℝ) : Set (Disk a r) :=
  {x | ‖x.val‖ = r/2}

lemma circle_subset (x : Disk a r) (hx : ‖x.val‖ < r/2) :
    circle a r ⊆ {x}ᶜ := fun _ hy e => hx.ne ((show _ = x from e) ▸ hy)

lemma regular_disk : BettiRegular (Disk a r) :=
  BettiRegular.normed.isOpen Metric.isOpen_ball

lemma point_pure (x : Disk a r) : PureSupport a ({x} : Set (Disk a r)) :=
  PureSupport.singleton regular_disk
    ((HolIsoAt.subtype_val (Metric.isOpen_ball.mem_nhds x.2)).hasDim_iff.mpr
      (pureDim_cn a x))

def shift (x : Disk a r) : C(Disk a r, Cn a) :=
  ⟨fun y => y.val - x.val, by fun_prop⟩

lemma shift_mapsTo (x : Disk a r) : MapsTo (shift x) {x}ᶜ {0}ᶜ :=
  fun _ hy he => hy (Subtype.ext (sub_eq_zero.mp he))

lemma point_theta [ThetaPurity] (x : Disk a r) :
    theta R a {x} = subPull R _ (shift_mapsTo x) _ (stdTheta R a) := by
  symm
  apply (point_pure x).subPull_stdTheta R
  intro y hy
  obtain rfl : y = x := hy
  refine NormalCoord.singleton ?_ (sub_self _)
  have h := HolIsoAt.ofHomeomorph (x := y.val) (Homeomorph.subRight y.val)
    (regAt_id.sub regAt_const) (regAt_id.add regAt_const)
  exact h.comp (.subtype_val (Metric.isOpen_ball.mem_nhds y.2))

lemma circle_eq [ThetaPurity] (x y : Disk a r)
    (hx : ‖x.val‖ < r/2) (hy : ‖y.val‖ < r/2) :
    subForget R (circle_subset x hx) _ (theta R a {x}) =
      subForget R (circle_subset y hy) _ (theta R a {y}) := by
  let P := Disk a (r/2)
  let p : P := ⟨x, mem_ball_zero_iff.mpr hx⟩
  let q : P := ⟨y, mem_ball_zero_iff.mpr hy⟩
  have : ContractibleSpace P := (convex_ball _ _).contractibleSpace ⟨_,p.property⟩
  let f : C(Disk a r × P, Cn a) :=
    ⟨fun z => z.1.val - z.2.val, by fun_prop⟩
  rw [point_theta, point_theta, subForget_subPull, subForget_subPull]
  refine subPull_homotopy f ?_ _ _ _ _ p q (fun _ => rfl) (fun _ => rfl) _
  rintro ⟨z,t⟩ (hz : ‖z.val‖ = _) e
  rw [show z.val = t.val from sub_eq_zero.mp e] at hz
  exact (mem_ball_zero_iff.mp t.2).ne hz

lemma center_small (x : Disk a r) (hx : x.val = 0) : ‖x.val‖ < r/2 := by
  have := mem_ball_zero_iff.mp x.property
  rw [hx, norm_zero] at *
  positivity

lemma bijective_circle (x : Disk a r) (hx : x.val = 0) (i : ℤ) :
    Function.Bijective (subForget R (circle_subset x (center_small x hx)) i) := by
  have hr : 0 < r := by simpa [hx] using mem_ball_zero_iff.mp x.property
  let D : Set (Disk a r) := {x}ᶜ
  have hn (y : D) : ‖y.val.val‖ ∈ Ioo 0 r := by
    refine ⟨norm_pos_iff.mpr fun e => y.2 ?_, mem_ball_zero_iff.mp y.val.property⟩
    exact Subtype.ext (e.trans hx.symm)
  let F (t : unitInterval) (y : D) := (1-t.val) * (r/2) + t.val * ‖y.val.val‖
  have hf t y : F t y ∈ Ioo 0 r :=
    (convex_Ioo (𝕜 := ℝ) _ _) (show r/2 ∈ Ioo 0 r from ⟨half_pos hr, half_lt_self hr⟩)
      (hn y) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel ..)
  let g : C(unitInterval × D, Cn a) :=
    ⟨fun (t,y) => (F t y / ‖y.val.val‖) • y.val.val,
      by fun_prop (disch := intro p; exact (hn p.2).1.ne')⟩
  have hg t y : ‖g (t,y)‖ = F t y :=
    (norm_smul_of_nonneg (div_nonneg (hf t y).1.le (hn y).1.le) _).trans
      (div_mul_cancel₀ _ (hn y).1.ne')
  let g₀ : C(unitInterval × D, Disk a r) :=
    ⟨fun p => ⟨g p, mem_ball_zero_iff.mpr ((hg p.1 p.2).trans_lt (hf p.1 p.2).2)⟩, by fun_prop⟩
  have hg₀ (p) : g₀ p ∈ D := by
    rintro (e : g₀ p = x)
    have hh : g p = 0 := (congrArg Subtype.val e).trans hx
    exact (norm_pos_iff.mp ((hf p.1 p.2).1.trans_eq (hg p.1 p.2).symm)) hh
  let H : C(unitInterval × D, D) :=
    ⟨fun p => ⟨_,hg₀ p⟩, by fun_prop⟩
  let inv : C(D, circle a r) :=
    ⟨fun y => ⟨g₀ (0,y), (hg 0 y).trans (by simp [F])⟩, by fun_prop⟩
  let j : C(circle a r, D) :=
    ⟨Set.inclusion (circle_subset x (center_small x hx)), continuous_inclusion _⟩
  have he : inv.comp j = .id _ := by
    refine ContinuousMap.ext fun y => Subtype.ext (Subtype.ext ?_)
    change (F 0 (j y) / ‖y.val.val‖) • y.val.val = y.val.val
    have e : ‖y.val.val‖ = r/2 := y.2
    simp [F,e, (half_pos hr).ne']
  have hl : (inv.comp j).Homotopic (.id _) := by rw [he]
  refine subForget_bijective R _ ⟨j, inv, hl, ⟨⟨H, fun _ => rfl, fun y => ?_⟩⟩⟩ rfl i
  refine Subtype.ext (Subtype.ext ?_)
  change (F 1 y / ‖y.val.val‖) • y.val.val = y.val.val
  simp [F,(hn y).1.ne']

attribute [local irreducible] theta subForget
lemma circle_finite [ThetaPurity] {S : Set (Disk a r)} (hf : S.Finite)
    (hs : ∀ y ∈ S, ‖y.val‖ < r/2) (hS : circle a r ⊆ Sᶜ)
    (x : Disk a r) (hx : x.val = 0) :
    subForget R hS _ (theta R a S) =
      S.ncard • subForget R (circle_subset x (center_small x hx)) _ (theta R a {x}) := by
  have := hf.fintype
  simp only [theta_finite R regular_disk (S := S) (fun y _ => point_pure y), map_sum,
    show S.ncard = Fintype.card S by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card],
    ← Finset.card_univ (α := S), ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [subForget_subForget]
  exact circle_eq R y x (hs _ y.2) (center_small x hx)
variable {R}

lemma disk_conservation [ThetaPurity] {P : Type} [TopologicalSpace P] [ContractibleSpace P]
    {T : Set X} (c : subH R Tᶜ (2*a)) (F : C(Disk a r × P, X))
    (avoid : ∀ y p, F (y,p) ∈ T → ‖y.val‖ < r/2)
    (g g' : C(Disk a r, X)) (p p' : P) (e : ∀ y, g y = F (y,p)) (e' : ∀ y, g' y = F (y,p'))
    (x : Disk a r) (hx : x.val = 0) (hg : MapsTo g {x}ᶜ Tᶜ)
    (hf : (g' ⁻¹' T).Finite)
    (ht : subPull R g' (s := (g' ⁻¹' T)ᶜ) (mapsTo_preimage _ Tᶜ) _ c = theta R a (g' ⁻¹' T)) :
    subPull R g hg _ c = (g' ⁻¹' T).ncard • theta R a {x} := by
  let S := g' ⁻¹' T
  have hs (y) (hy : y ∈ S) : ‖y.val‖ < r/2 := avoid y p' ((e' y) ▸ hy)
  have hS : circle a r ⊆ Sᶜ := fun _ hy hy' => (hs _ hy').ne hy
  apply (bijective_circle R x hx _).injective
  rw [subForget_subPull,map_nsmul]
  calc
    _ = subForget R hS _ (subPull R g' (s := (g' ⁻¹' T)ᶜ) (mapsTo_preimage _ Tᶜ) _ c) := by
      rw [subForget_subPull]
      refine subPull_homotopy F ?_ g g' _ _ p p' e e' c
      exact fun z hy hy' => (avoid z.1 z.2 hy').ne hy
    _ = _ := by
      rw [ht]
      exact circle_finite R hf hs hS x hx

end Conservation
end OAI.NumberTheory.Transcendence.Betti
