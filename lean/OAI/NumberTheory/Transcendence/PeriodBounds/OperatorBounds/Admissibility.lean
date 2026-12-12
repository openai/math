module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.PresentationMaps

/-!
# Valid realms

Operations with matrices in the coefficient field preserve the strict and small loci.
Shifts can be done with any coefficient field cash achieving the right charged log cost
(even convergently; using the dimension cap).

Adapted from Schanuel.Presentation Lat + Lat/API, Schanuel.Presentation.LatticeMaps
and PadicSchanuel.Lattices Lat + Lat/API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis
open Filter Topology Matrix

variable {ι : Type} [Hot] {C : PriceSystem ι} {d e : Bulk ι} {X Y : Frame ι}

namespace AmbientLattice
variable {x : AmbientLattice C d X} {y : AmbientLattice C d Y} {M N : Mats Y X}

lemma vol_legal (x : AmbientLattice C d X) : vol x ∈ HeightGroup.legal := by
  cases C using PriceSystem.split
  · exact Lat.vol_legal x
  · exact ValuedLattice.vol_legal x

lemma trim_vol_gap (h : ∀ ε > 0, vol x ≤ vol y + algebraMap ℝ _ ε) : vol x ≤ vol y := by
  cases C using PriceSystem.split <;> exact trim_gap h

lemma Arrow.of_shift (dy : Cap C.U (fun i => Y.dim i / d i))
    (h : ∀ r : ℝ, 0 < r → x.Arrow (ShiftedLattice.shift y r) M) : x.Arrow y M := by
  have hlo : y ≤ x.merge y M := (merge_le.mp le_rfl).2
  rw [arrow_iff_merge_vol]
  refine le_antisymm (trim_vol_gap (fun r hr => ?_)) (vol_mono hlo)
  obtain ⟨K,hK⟩ := dy
  have hk : 0 < max K 1 := by positivity
  let s := r / max K 1
  have hs : 0 < s := div_pos hr hk
  refine (vol_mono (merge_le.mpr ⟨h _ hs, le_shift y hs.le⟩)).trans ?_
  rw [vol_shift, ← OAI.Analysis.trim_const]
  gcongr
  apply OAI.Analysis.trim_mono
  exact hK.mono fun i hi => by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (hi.trans (le_max_left ..)) hs.le).trans_eq
      (div_mul_cancel₀ r hk.ne')

lemma Arrow.scaled (h : x.Arrow y M) (dy : Cap C.U (fun i => Y.dim i / d i)) {r : ℝ}
    (hn : ∀ s, r < s → ∀ᶠ i in C.U, ∃ c : ℂ, C.v c ≤ Real.exp (s / C.t i) ∧ N i = c • M i) :
    x.Arrow (ShiftedLattice.shift y r) N :=
  of_shift dy fun _ hs => by rw [shift_shift]; exact h.smul (hn _ ((lt_add_iff_pos_right _).mpr hs))

lemma push_cash (x : AmbientLattice C d X) (dx : Cap C.U (fun i => X.dim i / d i))
    (c : ι → ℂ) (hn : ∀ i, c i ≠ 0) {s : ℝ}
    (hs : Tendsto (fun i => C.t i * Real.log (C.v (c i))) C.U (𝓝 s)) :
    x.push X _ (fun i => .csmul_one (hn i)) = shift x s := by
  have hp i : 0 < C.v (c i) := (C.v.pos_iff).mpr (hn i)
  refine push_eq_of_inverse (N := fun i => (c i)⁻¹ • 1) (fun i => by simp [hn]) ?_ ?_
  · exact x.arrow_one.scaled dx fun _ hr =>
      (hs.eventually (ge_mem_nhds hr)).mono fun i hi => ⟨_, (Real.log_le_iff_le_exp (hp i)).mp
        ((le_div_iff₀' (C.t_pos i)).mpr hi), rfl⟩
  · refine shift_arrow.mpr (x.arrow_one.scaled dx fun _ hr =>
      (hs.neg.eventually (ge_mem_nhds hr)).mono fun i hi => ⟨_, ?_, rfl⟩)
    rwa [map_inv₀, ← Real.log_le_iff_le_exp (inv_pos.mpr (hp i)),
      le_div_iff₀' (C.t_pos i), Real.log_inv, mul_neg]

end AmbientLattice

variable (C)

namespace Scroll

lemma lat_rescale (p : Scroll C.mood d X) (s : C.Fits d e) :
    (p.rescale s).lat C = (p.lat C).rescale s := by
  cases C using PriceSystem.split
  · exact Rep.rescale_lat (p.arch ..) s
  · exact ValuedPresentation.rescale_lat (p.frost ..) s

lemma lat_reindex (p : Scroll C.mood d X) (Y s) :
    (p.reindex Y s).lat C = (p.lat C).reindex Y s := by
  cases C using PriceSystem.split
  · exact Rep.reindex_lat (p.arch ..) Y s
  · exact ValuedPresentation.reindex_lat (p.frost ..) Y s

lemma lat_push (p : Scroll C.mood d X) (Y M h k) :
    (p.push Y M h k).lat C = (p.lat C).push Y M h := by
  cases C using PriceSystem.split
  · exact Rep.push_lat (p.arch ..) Y M h
  · exact ValuedPresentation.push_lat (p.frost ..) Y M h

lemma lat_fiber (p : Scroll C.mood d (X.sum Y)) :
    p.fiber.lat C = (p.lat C).pull Y _ (fun _ => .inr ..) := by
  cases C using PriceSystem.split
  · exact Rep.fiber_lat (p.arch ..)
  · exact ValuedPresentation.fiber_lat (p.frost ..)

lemma lat_sum (p : Scroll C.mood d X) (q : Scroll C.mood d Y) :
    (p.sum q).lat C = (p.lat C).sum (q.lat C) := by
  cases C using PriceSystem.split
  · exact Rep.sum_lat (p.arch ..) (q.arch ..)
  · exact ValuedPresentation.sum_lat (p.frost ..) (q.frost ..)

lemma lat_pull (p : Scroll C.mood d Y) (X M h k) :
    (p.pull X M h k).lat C = (p.lat C).pull X M h := by
  cases C using PriceSystem.split with
  | arch b s c =>
    let p' := (p.pull X M h k).arch s c
    change p'.lat = (p.arch s c).lat.pull ..
    rw [← Rep.pull_lat]
    have t (r : Rep (b.env s c) d X) : r.Lit p' 1 ↔ r.Lit ((p.arch s c).pull X M h) 1 := by
      simp only [p', Rep.Lit, Rep.pull_pp, arch, pp_pull, PP.Action, PP.sol_pullK, PP.sol_pull]
      rfl
    exact le_antisymm ((t _).mp (Rep.lit_one _)).lat_le ((t _).mpr (Rep.lit_one _)).lat_le
  | frost b box s c =>
    let p' := (p.pull X M h k).frost s c
    change p'.lat = (p.frost s c).lat.pull ..
    rw [← ValuedPresentation.pull_lat]
    have t (r : ValuedPresentation (b.envₚ s c) d X) : r.Lit p' 1 ↔ r.Lit ((p.frost s c).pull X M h) 1 := by
      simp only [p', ValuedPresentation.Lit, ValuedPresentation.pull_pp, frost, pp_pull, PP.Action, PP.sol_pullK, PP.sol_pull]
      rfl
    exact le_antisymm ((t _).mp (ValuedPresentation.lit_one _)).lat_le ((t _).mpr (ValuedPresentation.lit_one _)).lat_le

lemma lat_merge (p : Scroll C.mood d X) (q : Scroll C.mood d Y) (M k) :
    (p.merge q M k).lat C = (p.lat C).merge (q.lat C) M := by
  erw [merge, lat_push, lat_sum]; rfl

lemma lat_guardAlong (p : Scroll C.mood d X) (q : Scroll C.mood d Y) (M k) :
    (p.guardAlong q M k).lat C = (p.lat C).guardAlong (q.lat C) M := by
  erw [guardAlong, lat_pull, lat_sum]; rfl

lemma lat_stoke (p : Scroll C.mood d X) (c h k) {s : ℝ}
    (hs : Tendsto (fun i => C.t i * Real.log (C.v (c i))) C.U (𝓝 s)) :
    (p.stoke c h k).lat C = ShiftedLattice.shift (p.lat C) s := by
  erw [stoke, lat_push, AmbientLattice.push_cash _ p.dim _ h hs]

lemma lat_shift (p : Scroll C.mood d X) (s : ℝ) :
    (p.shift s).lat C = ShiftedLattice.shift (p.lat C) s :=
  p.lat_stoke C _ _ _ (C.mood.tendsto_cash s)

end Scroll

namespace AmbientLattice.Valid
variable {C} {x x' : AmbientLattice C d X} {y : AmbientLattice C d Y} {σ : Kind}

omit [Hot] in
lemma strict (h : x.Valid σ) : x.Strict := by
  cases σ
  · exact h
  · exact AmbientLattice.Good.strict h

omit [Hot] in
lemma dim (h : x.Valid σ) : Cap C.U (fun i => X.dim i / d i) := by
  obtain ⟨p,_⟩ := h.strict
  exact p.dim

lemma rescale (h : x.Valid σ) (s : C.Fits d e) : (x.rescale s).Valid σ := by
  cases σ
  · obtain ⟨p,rfl⟩ := h
    exact ⟨_,p.lat_rescale C s⟩
  · obtain ⟨p,h,rfl⟩ := h
    exact ⟨_, h.rescale s, p.lat_rescale C s⟩

lemma push (h : x.Valid σ) (Y : Frame ι) (M : Mats Y X) (hm) (k : InMats C.K M) :
    (x.push Y M hm).Valid σ := by
  cases σ
  · obtain ⟨p,rfl⟩ := h
    exact ⟨_, p.lat_push C _ _ _ k⟩
  · obtain ⟨p,h,rfl⟩ := h
    exact ⟨_, h.push .., p.lat_push C _ _ _ k⟩

lemma pull (h : y.Valid σ) (X : Frame ι) (M : Mats Y X) (hm) (k : InMats C.K M) :
    (y.pull X M hm).Valid σ := by
  cases σ
  · obtain ⟨p,rfl⟩ := h
    exact ⟨_, p.lat_pull C _ _ _ k⟩
  · obtain ⟨p,h,rfl⟩ := h
    exact ⟨_, h.pull .., p.lat_pull C _ _ _ k⟩

lemma sum (h : x.Valid σ) (g : y.Valid σ) : (x.sum y).Valid σ := by
  cases σ
  · obtain ⟨p,rfl⟩ := h
    obtain ⟨q,rfl⟩ := g
    exact ⟨_, p.lat_sum C q⟩
  · obtain ⟨p,h,rfl⟩ := h
    obtain ⟨q,g,rfl⟩ := g
    exact ⟨_, h.sum g, p.lat_sum C q⟩

lemma reindex (h : x.Valid σ) (Y s) : (x.reindex Y s).Valid σ :=
  h.push _ _ _ (fun _ => .pmat _)

lemma merge (h : x.Valid σ) (g : y.Valid σ) (M : Mats Y X) (k : InMats C.K M) :
    (x.merge y M).Valid σ :=
  (h.sum g).push _ _ _ (fun i => .cols (k i) .one)

lemma guardAlong (h : x.Valid σ) (g : y.Valid σ) (M : Mats Y X) (k : InMats C.K M) :
    (x.guardAlong y M).Valid σ :=
  (h.sum g).pull _ _ _ (fun i => .rows .one (k i))

lemma sup (h : x.Valid σ) (g : x'.Valid σ) : (x ⊔ x').Valid σ :=
  merge_one x x' ▸ h.merge g 1 .one

lemma inf (h : x.Valid σ) (g : x'.Valid σ) : (x ⊓ x').Valid σ :=
  guardAlong_one x x' ▸ h.guardAlong g 1 .one

lemma shift (h : x.Valid σ) (s : ℝ) : (ShiftedLattice.shift x s).Valid σ := by
  rw [← push_cash x h.dim _ (C.mood.cash_ne s) (C.mood.tendsto_cash s)]
  exact h.push _ _ _ (fun _ => .csmul (C.mood.cash_mem s _) .one)

lemma move {A B : Safe C.mood} {x : Ground C A} (h : x.Valid σ) (g : Twist A B) :
    (g.move C x).Valid σ :=
  (h.rescale _).push _ _ _ g.field

end AmbientLattice.Valid
end OAI.NumberTheory.Transcendence.PeriodBounds
