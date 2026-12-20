module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Neutral
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Continuity
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.IsoLat
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Modify

/-!
# Passing a local lattice test

Passing means that the full reduction, intersected with the base
lattice, is sent into a prescribed lattice under a local map.
This condition on a cut is closed, and functorial on neutral cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle

open Tower Stage Filter

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

section
variable (A : W.Bundle) (v : V) {T : Tower (W.motion v)}
  (g : A.loc v ⟶ₜ T) (L : T.Lat)

def Pass (X : A.obj.Cut) : Prop :=
  ∀ ⦃x⦄, x ∈ A.base v → x ∈ A.red v X → g x ∈ L

omit [W.Sound] in
theorem pass_iff {d M} (ha : g.Sends (A.base v) M) (hb : g.Sends ((A.base v).down d) L)
    (X) :
    A.Pass v g L X ↔ A.trace v d X ≤ (g.win ha hb).ker := by
  constructor
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := Sub.mem_cut.mp hy
    rw [Obj.Hom.mem_ker,Hom.win_cls,Lat.cls_eq_zero]
    exact h x.property hx
  · intro h x hx hX
    have k := h (Sub.mem_cut.mpr ⟨⟨x,hx⟩,hX,rfl⟩)
    rw [Obj.Hom.mem_ker,Hom.win_cls,Lat.cls_eq_zero] at k
    exact k


omit [W.Sound] in
private theorem window_for :
    ∃ d M, 0 ≤ d ∧ g.Sends (A.base v) M ∧ g.Sends ((A.base v).down d) L := by
  obtain ⟨b,hb⟩ := g.sends_tail (A.base v)
  obtain ⟨d,hd,h⟩ := ((eventually_ge_atTop 0).and ((T.tail b).ev_down_le L)).exists
  exact ⟨_,_,hd,hb,(hb.down d).mono le_rfl h⟩

theorem isClosed_pass : IsClosed {X | A.Pass v g L X} := by
  obtain ⟨_,_,_,ha,hb⟩ := A.window_for v g L
  simp only [A.pass_iff v g L ha hb]
  exact isClosed_le (A.continuous_cut_red ..) continuous_const

theorem pass_bot : A.Pass v g L ⊥ := by
  obtain ⟨_,_,_,ha,hb⟩ := A.window_for v g L
  simp [A.pass_iff v g L ha hb]

end

variable {A B : W.Bundle} {v : V} {T : Tower (W.motion v)} {L : T.Lat}
  {g : B.loc v ⟶ₜ T} {f : A.obj ⟶ₒ B.obj} {k : A.loc v ⟶ₜ B.loc v}
  {X : A.obj.Cut} {Y : B.obj.Cut}

theorem Pass.comp_spec (h : B.Pass v g L Y) (p : A.Spec B f v k) (hle : f.map X ≤ Y) :
    A.Pass v (g.comp k) L X :=
  fun _ hx hx' => h (p.sends hx) (p.carries hle hx')


theorem Semistable.pass_grade
    (a : A.Semistable) (b : B.Semistable) (i : A.Integral B f) (p : A.Spec B f v k)
    (hx : A.Neutral X) (hy : B.Neutral Y)
    (h : A.Pass v (g.comp k) L X) (h' : B.Pass v g L Y) :
    B.Pass v g L (f.map X ⊔ Y) := by
  obtain ⟨d,_,hd,ha,hb⟩ := B.window_for v g L
  rw [B.pass_iff v g L ha hb,(a.trace_grade b i p hx hy hd).2]
  refine sup_le ?_ ((B.pass_iff v g L ha hb Y).mp h')
  rw [Obj.Hom.map_le]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Sub.mem_cut.mp hx
  rw [Obj.Hom.mem_ker,Spec.bar,Hom.win_cls,Hom.win_cls,Lat.cls_eq_zero]
  exact h y.property hy

theorem Semistable.pass_sup {Y' : B.obj.Cut} (b : B.Semistable)
    (hy : B.Neutral Y) (hy' : B.Neutral Y')
    (h : B.Pass v g L Y) (h' : B.Pass v g L Y') :
    B.Pass v g L (Y ⊔ Y') := by
  simpa using b.pass_grade b B.integral_id (B.spec_id v) hy hy' h h'


/-- Restrict the source and modify the target. -/
theorem Integral.pass_modify (i : A.Integral B f) (L : B.Bases)
    (h : ∀ᶠ v in cofinite, L v = B.base v) (hx : A.Good X)
    (hp : ∀ v, A.Pass v (A.hot B f v) (L v) X) :
    (A.sub X hx).Integral (B.modify L h) (f.comp X.incl) := by
  refine (i.comp (A.integral_incl X hx)).modify_right L h ?_
  intro v
  rw [((i.specialize v).comp (A.spec_incl X hx v)).hot]
  exact fun x k => hp v k x.property

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
