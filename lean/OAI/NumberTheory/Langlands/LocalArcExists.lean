module

public import OAI.NumberTheory.Langlands.LocalArc
public import OAI.NumberTheory.Langlands.MapBar
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.PlacePt.TransportLift
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
import OAI.NumberTheory.Langlands.ClosureHom.Abs

/-!
# Existence of local arcs

Given prolongations, we can specify the global and local field embeddings,
or the motion arc provided its compact part transports the points.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
  {v : Place F} {w : Place E}
  (P : Prolong K ι v) (Q : Prolong K ι' w)

lemma Prolong.denseRange_loc : DenseRange P.loc.base := P.loc_base.symm ▸ v.denseRange

lemma Prolong.galMap_loc_injective : Function.Injective P.loc.galMap :=
  P.loc.galMap_injective_of_denseRange P.denseRange_loc

namespace LocalArc

lemma carries_norm (a : MotionArc K ι ι') (r : AlgClosure ℚ) :
    P.pt.abv (GalCompact.gal K a.k r) = Q.pt.abv r ↔
      ‖P.loc.bar (ι.bar (GalCompact.gal K a.k r))‖ =
        ‖Q.loc.bar (a.f.bar (ι.bar (GalCompact.gal K a.k r)))‖ := by
  have : a.f.bar (ι.bar (GalCompact.gal K a.k r)) = ι'.bar r :=
    congrArg (fun f => f.bar r) a.eq
  rw [this, P.abv, Q.abv]

theorem exists_square (f : ClosureHom F E) (g : ClosureHom v.Comp w.Comp)
    (hc : Continuous g.base) (hs : g.comp P.loc = Q.loc.comp f) :
    ∃ b : LocalArc P Q, b.a.f = f ∧ b.g = g := by
  obtain ⟨a, rfl⟩ := MotionArc.exists_arc K ι ι' f
  have h (r) : P.pt.abv (GalCompact.gal K a.k r) = Q.pt.abv r := by
    rw [carries_norm]
    suffices ∀ t, ‖P.loc.bar t‖ = ‖Q.loc.bar (a.f.bar t)‖ from this _
    intro t
    have : g.bar (P.loc.bar t) = Q.loc.bar (a.f.bar t) :=
      congrArg (fun f => f.bar t) hs
    rw [← this, (g.isometry_bar hc).norm_map_of_map_zero (map_zero _)]
  obtain ⟨k, hk, hk'⟩ := PlacePt.exists_transport _ h
  exact ⟨⟨⟨a.f, k, by rw [hk', a.eq]⟩, g, hc, hs, hk⟩, rfl, rfl⟩

theorem exists_base (f : F →+* E) (g : ClosureHom v.Comp w.Comp)
    (hc : Continuous g.base)
    (hs : ∀ t, g.base (algebraMap F _ t) = algebraMap E _ (f t)) :
    ∃ b : LocalArc P Q, b.a.f.base = f ∧ b.g = g := by
  obtain ⟨σ, hσ⟩ := ClosureHom.exists_auto (Q.loc.comp (.of f)) (g.comp P.loc) (by
    rw [ClosureHom.comp_base, ClosureHom.comp_base, P.loc_base, Q.loc_base]
    exact (RingHom.ext hs).symm)
  rw [ClosureHom.comp_assoc] at hσ
  obtain ⟨b, hb, rfl⟩ := exists_square P Q _ g hc hσ.symm
  exact ⟨b, by rw [hb]; rfl, rfl⟩

theorem exists_map (f : F →+* E) (h : w.restrict f = v)
    (g : ClosureHom v.Comp w.Comp) (hg : g.base = Place.map f h) :
    ∃ b : LocalArc P Q, b.a.f.base = f ∧ b.g = g :=
  exists_base P Q f g (by rw [hg]; exact Place.continuous_map ..)
    (by simp [hg])

theorem exists_mapBar (f : F →+* E) (h : w.restrict f = v) :
    ∃ b : LocalArc P Q, b.a.f.base = f ∧ b.g = Place.mapBar f h :=
  exists_map P Q f h _ rfl

variable {P Q} (a : MotionArc K ι ι') (hc : a.k ∈ PlacePt.transport Q.pt P.pt)

include hc in
lemma norm_loc (t : AlgClosure F) : ‖P.loc.bar t‖ = ‖Q.loc.bar (a.f.bar t)‖ := by
  obtain ⟨r, rfl⟩ := (ι.bijective_bar ι.finite).surjective t
  obtain ⟨r, rfl⟩ := (GalCompact.gal K a.k).surjective r
  exact (carries_norm ..).mp (PlacePt.gal_transport hc r)

include hc in
lemma restrict_of_carries : w.restrict a.f.base = v := by
  refine Place.ext fun t => ?_
  have he := norm_loc a hc (algebraMap _ _ t)
  rw [P.loc.commutes, a.f.commutes, Q.loc.commutes, P.loc_base, Q.loc_base,
    norm_algebraMap'', norm_algebraMap'', Place.norm_algebraMap, Place.norm_algebraMap] at he
  rw [Place.abv_restrict]
  exact he.symm

theorem restrict (b : LocalArc P Q) : w.restrict b.a.f.base = v :=
  restrict_of_carries b.a b.carries

include hc in
theorem exists_carries : ∃ b : LocalArc P Q, b.a = a := by
  let g := Place.mapBar a.f.base (restrict_of_carries a hc)
  have hg : Continuous g.base := Place.continuous_map ..
  obtain ⟨σ, hσ⟩ := ClosureHom.exists_auto (g.comp P.loc) (Q.loc.comp a.f) (by
    rw [ClosureHom.comp_base, ClosureHom.comp_base, P.loc_base, Q.loc_base]
    exact RingHom.ext (Place.map_algebraMap _ _))
  have h : σ ∈ Set.range P.loc.galMap := by
    rw [P.loc.mem_range_galMap_iff_norm P.denseRange_loc]
    intro t
    have : g.bar (P.loc.bar (σ t)) = Q.loc.bar (a.f.bar t) :=
      congrArg (fun f => f.bar t) hσ
    conv_lhs => rw [← (g.isometry_bar hg).norm_map_of_map_zero (map_zero _), this]
    exact (norm_loc a hc t).symm
  obtain ⟨τ, rfl⟩ := h
  refine ⟨⟨a, g.comp (.auto τ), hg, ?_, hc⟩, rfl⟩
  rw [ClosureHom.comp_assoc, ClosureHom.auto_comp, ← ClosureHom.comp_assoc, hσ]

variable (P)

theorem exists_above (a : MotionArc K ι ι') :
    ∃ (w : Place E) (Q : Prolong K ι' w) (b : LocalArc P Q),
      b.a = a ∧ ((1, a.k) : TimeGroup K) • Q.pt = P.pt := by
  obtain ⟨Q, hQ⟩ := Prolong.exists_pt ι' _ (((1, a.k) : TimeGroup K)⁻¹ • P.pt) rfl
  replace hQ := (eq_inv_smul_iff.mp hQ)
  obtain ⟨b, hb⟩ := exists_carries a (PlacePt.mem_transport _ hQ)
  exact ⟨_, Q, b, hb, hQ⟩

theorem exists_incl (f : ClosureHom F E) (h : f.comp ι = ι') :
    ∃ (w : Place E) (Q : Prolong K ι' w) (b : LocalArc P Q),
      b.a = MotionArc.incl K f h ∧ Q.pt = P.pt := by
  obtain ⟨w, Q, b, hb, hQ⟩ := exists_above P (MotionArc.incl K f h)
  exact ⟨w, Q, b, hb, (one_smul (TimeGroup K) Q.pt).symm.trans hQ⟩

theorem exists_above_fin {v : FinPlace F} (P : Prolong K ι v)
    (a : MotionArc K ι ι') :
    ∃ (w : FinPlace E) (Q : Prolong K ι' w) (b : LocalArc P Q),
      b.a = a ∧ ((1, a.k) : TimeGroup K) • Q.pt = P.pt := by
  obtain ⟨(w|w), Q, b, hb⟩ := exists_above P a
  · exact ⟨w, Q, b, hb⟩
  · cases b.restrict

theorem exists_above_inf {v : NumberField.InfinitePlace F} (P : Prolong K ι v)
    (a : MotionArc K ι ι') :
    ∃ (w : NumberField.InfinitePlace E) (Q : Prolong K ι' w) (b : LocalArc P Q),
      b.a = a ∧ ((1, a.k) : TimeGroup K) • Q.pt = P.pt := by
  obtain ⟨(w|w), Q, b, hb⟩ := exists_above P a
  · cases b.restrict
  · exact ⟨w, Q, b, hb⟩

variable {P}

theorem g_base (b : LocalArc P Q) : b.g.base = Place.map b.a.f.base b.restrict := by
  refine RingHom.ext (v.comp_ext b.continuous (Place.continuous_map ..) fun x => ?_)
  have he : b.g.base (P.loc.base x) = Q.loc.base (b.a.f.base x) :=
    congrArg (fun f => f.base x) b.square
  rw [Place.map_algebraMap, ← Q.loc_base, ← P.loc_base]
  exact he

theorem a_injective : Function.Injective (fun b : LocalArc P Q => b.a) := by
  intro b c h
  change b.a = c.a at h
  refine LocalArc.ext h ?_
  have he : b.g.comp P.loc = c.g.comp P.loc := by rw [b.square, c.square, h]
  ext x
  exact (P.loc.denseRange_bar P.denseRange_loc).induction_on x (isClosed_eq
    (b.g.isometry_bar b.continuous).continuous
    (c.g.isometry_bar c.continuous).continuous)
    (fun t => congrArg (fun f => f.bar t) he)

end LocalArc
end OAI.NumberTheory.Langlands
