module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking

/-!
# Principal localization through any mark

The pointed Around syntax lets one work with successive
choices of anchor neighborhood. Here one starts through
an arbitrary mark (`PrincipalChart`). Uses and adapts Around
and GeometricPeriods.Core.Bases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open GeometricPeriods (Tin)

variable {H J K L : Hall}

/-- Principal chart through a mark. -/
def PrincipalChart (H : Hall) (s : H.Mark) (P : ∀ {J : Hall}, Pass J H → Prop) : Prop :=
  ∃ (J : Hall) (f : Pass J H), f.lift J.zero = s ∧ f.Principal ∧ P f

lemma oriel_zero (H : Hall) (P : ∀ {J : Hall}, Pass J H → Prop) :
    PrincipalChart H H.zero P ↔ Around H P := Iff.rfl

lemma Pass.factor_at {p : Pass J L} {r : L.A} (hp : p.Inlet r)
    (f : Pass H L) (s : H.Mark) (t : J.Mark) (e : p.lift t = f.lift s) (h : IsUnit (f.ψ r)) :
    ∃ g : Pass H J, g.lift s = t ∧ p.comp g = f := by
  obtain ⟨g,hg⟩ := hp.factor f.toHom h
  have : g.pt (H.loc s) = J.loc t :=
    hp.principal.pt_injective (show (p.toHom.comp g).pt _ = _ from by
      rw [hg, ← f.loc_lift, ← p.loc_lift, e])
  obtain ⟨g,rfl,z⟩ := g.through s t this
  exact ⟨g,z,Pass.eq hg s (by simpa only [Pass.comp_lift, ContinuousMap.comp_apply, z] using e)⟩

namespace PrincipalChart

variable {s : H.Mark} {P Q : ∀ {J : Hall}, Pass J H → Prop}

lemma mono (h : PrincipalChart H s P)
    (m : ∀ {J : Hall} (f : Pass J H), f.lift J.zero = s → f.Principal → P f → Q f) :
    PrincipalChart H s Q := by
  obtain ⟨_,f,e,i,p⟩ := h
  exact ⟨_,f,e,i,m f e i p⟩

lemma comp {f : Pass J H} (e : f.lift J.zero = s) (i : f.Principal)
    (h : Around J (fun g => P (f.comp g))) : PrincipalChart H s P := by
  obtain ⟨_,g,d,j,p⟩ := h
  exact ⟨_,_,(congrArg f.lift d).trans e,i.comp j,p⟩

lemma bind (h : PrincipalChart H s P)
    (m : ∀ {J : Hall} (f : Pass J H), f.lift J.zero = s → f.Principal → P f →
      Around J (fun g => Q (f.comp g))) : PrincipalChart H s Q := by
  obtain ⟨_,f,e,i,p⟩ := h
  exact comp e i (m f e i p)

variable [Tin]

lemma inlet (r : H.A) (hr : H.loc s r ≠ 0) : PrincipalChart H s (fun f => f.Inlet r) := by
  obtain ⟨_,f,e,h⟩ := Pass.inlet_mark s r hr
  exact ⟨_,f,h,e.principal,e⟩

/-- To find an oriel witness, suffice after localizing away 1. -/
lemma reset (m : ∀ {J : Hall} (f : Pass J H), f.lift J.zero = s → f.Inlet 1 →
    Around J (fun g => P (f.comp g))) : PrincipalChart H s P :=
  (inlet _ (by simp)).bind (fun f e _ h => m f e h)

lemma refine_chart {f : Pass J H} {r : H.A} (i : f.Inlet r)
    (g : Pass L H) (s : J.Mark) (t : L.Mark) (e : f.lift s = g.lift t) :
    PrincipalChart L t (fun {K} p => p.Inlet (g.ψ r) ∧
      ∃ q : Pass K J, q.lift K.zero = s ∧ f.comp q = g.comp p) := by
  have h : L.loc t (g.ψ r) ≠ 0 := by
    rw [← Hom.pt_apply, ← g.loc_lift, ← e, f.loc_lift]
    exact (i.unit.map (J.loc s)).ne_zero
  exact (inlet _ h).mono (fun p ep _ j =>
    ⟨j, Pass.factor_at i _ _ s (e.trans (congrArg g.lift ep.symm)) j.unit⟩)

lemma pull (h : PrincipalChart H s P) (g : Pass L H) (t : L.Mark) (e : g.lift t = s)
    (m : ∀ {J K : Hall} (f : Pass J H), f.lift J.zero = s → f.Principal → P f →
       ∀ p : Pass K J, p.Pointed → P (f.comp p)) :
    PrincipalChart L t (fun p => P (g.comp p)) := by
  obtain ⟨_,f,d,⟨_,i⟩,p⟩ := h
  apply (refine_chart i g _ t (d.trans e.symm)).mono
  rintro K b _ _ ⟨-,a,ea,he⟩
  rw [← he]
  exact m f d i.principal p a ea

lemma and (h : PrincipalChart H s P) (k : PrincipalChart H s Q)
    (m : ∀ {J K : Hall} (f : Pass J H), P f →
       ∀ g : Pass K J, g.Pointed → g.Principal → P (f.comp g))
    (n : ∀ {J K : Hall} (f : Pass J H), Q f →
       ∀ g : Pass K J, g.Pointed → g.Principal → Q (f.comp g)) :
    PrincipalChart H s (fun f => P f ∧ Q f) := by
  obtain ⟨_,f,e,⟨_,i⟩,p⟩ := h
  apply k.bind
  intro J g d j q
  apply (refine_chart i g _ _ (e.trans d.symm)).mono
  rintro L y ey iy ⟨-,x,ex,he⟩
  have z : (f.comp x).Principal := by rw [he]; exact j.comp iy
  exact ⟨he ▸ m f p x ex (i.principal.of_comp z), n g q y ey iy⟩

end PrincipalChart

/-- Criterion for a set of principal opens to cover. -/
theorem span_iff_oriel [Tin] (H : Hall) (S : Set H.A) :
    Ideal.span S = ⊤ ↔
      ∀ s : H.Mark, PrincipalChart H s (fun f => ∃ r ∈ S, f.Inlet r) := by
  constructor
  · intro h s
    have : ∃ r ∈ S, H.loc s r ≠ 0 := by
      by_contra! n
      exact RingHom.ker_ne_top (H.loc s) (top_unique (h ▸ (Ideal.span_le.mpr (fun r => n r))))
    obtain ⟨r,hr,n⟩ := this
    exact (PrincipalChart.inlet r n).mono (fun _ _ _ i => ⟨_,hr,i⟩)
  · intro h
    refine Tin.see_span H none S (show ∀ s : H.Mark, ∃ r ∈ S, H.loc s r ≠ 0 from ?_)
    intro s
    obtain ⟨J,f,rfl,-,r,hr,i⟩ := h s
    rw [f.loc_lift]
    exact ⟨r,hr,(i.unit.map (J.loc J.zero)).ne_zero⟩

theorem PrincipalChart.span [Tin] {P : ∀ {J : Hall}, Pass J H → Prop}
    (h : ∀ s, PrincipalChart H s P) :
    Ideal.span {r : H.A | ∃ (J : Hall) (f : Pass J H), f.Inlet r ∧ P f} = ⊤ := by
  refine (span_iff_oriel _ _).mpr (fun s => (h s).mono ?_)
  rintro J f _ ⟨r,i⟩ p
  exact ⟨r,⟨J,f,i,p⟩,i⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
