module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LongView
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic

/-! # A local mean bound for rank defects of window readings -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

namespace Scores

variable {M : Type}

@[expose] def MeanEstimate (s : Scores A M) (U : Set G.Pt) (C : ℝ) : Prop :=
  ∀ x, (∀ p ∈ U, s.StrictAt (A.inc p) x) → ∀ t : ℝ, 0 < t →
    ∃ p ∈ U, t * (s.rank x - s.q (A.inc p) t x) ≤ C * s.height x

class MeanBound (s : Scores A M) : Prop where
  mean_bound (U : Set G.Pt) : IsOpen U → U.Nonempty →
    ∃ C : ℝ, 0 < C ∧ s.MeanEstimate U C

export MeanBound (mean_bound)

end Scores

namespace Wires

class MeanBound (W : Wires A k) : Prop where
  mean_bound (U : Set G.Pt) : IsOpen U → U.Nonempty →
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : W.C, (W.score (X := X) (Y := Y)).MeanEstimate U C

export MeanBound (mean_bound)

open Shadow

variable {W : Wires A k} [W.MeanBound]
variable {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}


instance {X Y : W.C} : (W.score (X := X) (Y := Y)).MeanBound where
  mean_bound U hu hn :=
    let ⟨C, h, e⟩ := W.mean_bound U hu hn
    ⟨C, h, e _ _⟩

theorem Frame.Good.meanBound (h : F.Good s) : s.MeanBound where
  mean_bound U hu hn := by
    obtain ⟨C, hc, e⟩ := W.mean_bound U hu hn
    refine ⟨C, hc, fun x hx t ht => ?_⟩
    obtain ⟨w, f, rfl⟩ := h.toSound.cover x
    have hf := fun p hp => (h.pres w).strictAt_iff.mp (hx p hp)
    obtain ⟨p, hp, k⟩ := e _ _ f hf t ht
    refine ⟨p, hp, ?_⟩
    rw [(h.pres w).rank, (h.pres w).q _ (hf p hp),
      (h.pres w).height (hf p hp).rat, ← sub_mul, ← mul_assoc, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_right k (h.pres w).pos.le


end Wires

namespace Ground.Region

theorem isOpen (D : G.Region) [G.Top] : IsOpen D.set := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  refine ⟨_, ?_, G.open_orbit p, MulAction.mem_orbit_self p⟩
  rintro _ ⟨z, rfl⟩
  exact D.stable z hp

end Ground.Region

namespace Scores

variable (D : G.Region) {M : Type} {s : Scores A M}

lemma MeanEstimate.restrict {U : Set D.set} {C}
    (h : s.MeanEstimate (Subtype.val '' U) C) :
    (s.restrict D).MeanEstimate U C := by
  intro x hx t ht
  have k : ∀ p ∈ Subtype.val '' U, s.StrictAt (A.inc p) x := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hx p hp).of_restrict
  obtain ⟨_, ⟨p, hp, rfl⟩, e⟩ := h x k t ht
  exact ⟨p, hp, e⟩

instance [G.Top] [s.MeanBound] : (s.restrict D).MeanBound where
  mean_bound U hu hn :=
    let ⟨C, h, e⟩ := s.mean_bound _ (D.isOpen.isOpenMap_subtype_val U hu) (hn.image _)
    ⟨C, h, e.restrict D⟩

end Scores

instance [G.Top] (D : G.Region) {W : Wires A k} [W.MeanBound] :
    (W.restrict D).MeanBound where
  mean_bound U hu hn :=
    let ⟨C, h, e⟩ := W.mean_bound _ (D.isOpen.isOpenMap_subtype_val U hu) (hn.image _)
    ⟨C, h, fun _ _ => (e _ _).restrict D⟩


/-! ## Restriction of cocompact bounds -/

namespace Scores

open Filter Topology

variable {M : Type}

/-- Strengthened cocompact bound: along (possibly partial) strict locus. -/
class Tail (s : Scores A M) : Prop where
  tail (x) (U) : U ∈ 𝓝 (s.rank x) →
    ∀ᶠ p in cocompact _, s.StrictAt p x → s.q p 0 x ∈ U

export Tail (tail)

instance {s : Scores A M} [s.Tail] : s.Compactifies where
  tendsto_q0 {x} hx U hu := by
    rw [mem_map]
    filter_upwards [s.tail x U hu] with p hp using hp (hx.strictAt p)

theorem restrict_tail {s : Scores A M} [s.Tail] (D : G.Region)
    (h : Tendsto (fun p : D.set => A.inc p.val) (cocompact _) (cocompact _)) :
    (s.restrict D).Tail where
  tail x U hu := by
    change ∀ᶠ p in cocompact D.set, _
    filter_upwards [h.eventually (s.tail x U hu)] with p hp hx using hp hx.of_restrict

end Scores

namespace Wires

open Filter Topology

class Tail (W : Wires A k) : Prop where
  tail {X Y : W.C} : (W.score (X := X) (Y := Y)).Tail

attribute [instance] Tail.tail

variable {W : Wires A k} [W.Tail]

instance : W.Compactifies where
  compactifies := inferInstance

theorem restrict_tail (D : G.Region)
    (h : Tendsto (fun p : D.set => A.inc p.val) (cocompact _) (cocompact _)) :
    (W.restrict D).Tail where
  tail := Scores.restrict_tail (s := W.score) D h


open Shadow

theorem Frame.Good.tail {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}
    (h : F.Good s) : s.Tail where
  tail x U hu := by
    obtain ⟨w, f, rfl⟩ := h.toSound.cover x
    rw [(h.pres w).rank] at hu
    let V := (· * (W.size w.obj)⁻¹) ⁻¹' U
    have hv : V ∈ 𝓝 (W.score.rank f) :=
      (continuous_id.mul continuous_const).continuousAt hu
    filter_upwards [W.score.tail f V hv] with p hp hx
    have hf := (h.pres w).strictAt_iff.mp hx
    rw [(h.pres w).q _ hf]
    exact hp hf
