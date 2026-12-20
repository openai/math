module
public import OAI.NumberTheory.ShaAV.Line.Basic
public import OAI.NumberTheory.ShaAV.PV.Morphisms

/-!
# Pullback of lines and sections
-/

public section
noncomputable section

namespace SAV.PV

variable {X Y Z : PV} {f : X → Y}

private def IsPull (f : X → Y) (L : Y.Line) (M : X.Line) : Prop :=
  ∀ (x : X) s, L.RegAt (f x) s → M.RegAt x (s ∘ f)

private theorem exists_isPull (hf : X.Reg Y f) (L : Y.Line) :
    ∃ M : X.Line, IsPull f L M := by
  choose t ht hne using L.exists_frame
  obtain ⟨M, hM⟩ := Line.exists_line (fun x => t (f x) ∘ f)
    (fun x => (hf.tendsto x).eventually ((ht _).nz (hne (f x))))
    (fun x => ((hf.tendsto x).eventually (ht (f x)).eventually).mono
      fun y hy => (((ht _).test (hne (f y))).mp hy).comp hf)
  exact ⟨M, fun x s hs => ((hM x).test (hne (f x))).mpr
    ((((ht _).test (hne (f x))).mp hs).comp hf)⟩

private theorem exists_pull (hf : X.Reg Y f) :
    ∃ e : Y.Line →* X.Line, ∀ L, IsPull f L (e L) := by
  choose p hp using exists_isPull hf
  refine ⟨⟨⟨p, ?_⟩, ?_⟩, hp⟩
  · exact Line.ext (fun x => ⟨1, hp _ x _ (Line.RegAt.one Y _),
      Line.RegAt.one X _, one_ne_zero⟩)
  · intro L M
    refine Line.ext fun x => ?_
    obtain ⟨s, hs, hs'⟩ := L.exists_frame (f x)
    obtain ⟨t, ht, ht'⟩ := M.exists_frame (f x)
    exact ⟨_, hp _ x _ (hs.mul ht), (hp L x s hs).mul (hp M x t ht), mul_ne_zero hs' ht'⟩

/-- Pullback, using the pulled-back pointwise bases. Only used on regular maps. -/
def pull (X Y : PV) (f : X → Y) : Y.Line →* X.Line :=
  Classical.epsilon (fun e => ∀ L, IsPull f L (e L))

namespace Line

variable {L : Y.Line} {s : Y → ℂ}

theorem RegAt.comp {x : X} (hf : X.Reg Y f) (hs : L.RegAt (f x) s) :
    (X.pull Y f L).RegAt x (s ∘ f) :=
  Classical.epsilon_spec (exists_pull hf) L x s hs

theorem comp_mem (hs : s ∈ L.Γ) (hf : X.Reg Y f) :
    s ∘ f ∈ (X.pull Y f L).Γ :=
  fun _ => (hs _).comp hf

theorem Unit.comp (hs : L.Unit s) (hf : X.Reg Y f) :
    (X.pull Y f L).Unit (s ∘ f) :=
  ⟨comp_mem hs.mem hf, fun _ => hs.ne _⟩

end Line

theorem pull_comp {g : Y → Z} (hg : Y.Reg Z g) (hf : X.Reg Y f) (L : Z.Line) :
    X.pull Z (g ∘ f) L = X.pull Y f (Y.pull Z g L) :=
  Line.ext (fun x =>
    let ⟨_, hs, hs'⟩ := L.exists_frame (g (f x))
    ⟨_, hs.comp (hg.comp hf), (hs.comp hg).comp hf, hs'⟩)

@[simp]
theorem pull_id (X : PV) (L : X.Line) : X.pull X id L = L :=
  Line.ext (fun x =>
    let ⟨_, hs, hs'⟩ := L.exists_frame x
    ⟨_, hs.comp (Reg.id X), hs, hs'⟩)

@[simp]
theorem pull_const (X Y : PV) (y : Y) (L : Y.Line) :
    X.pull Y (fun _ => y) L = 1 :=
  Line.ext (fun x =>
    let ⟨s, hs, hs'⟩ := L.exists_frame y
    ⟨_, hs.comp (Reg.const X Y y), Line.RegAt.const X x (s y), hs'⟩)

theorem cls_pull_one {L : Y.Line} (h : Y.cls L = 1) (hf : X.Reg Y f) :
    X.cls (X.pull Y f L) = 1 := by
  obtain ⟨s, hs⟩ := cls_eq_one_iff.mp h
  exact (hs.comp hf).cls_eq_one

theorem cls_pull_congr {L M : Y.Line} (h : Y.cls L = Y.cls M) (hf : X.Reg Y f) :
    X.cls (X.pull Y f L) = X.cls (X.pull Y f M) := by
  rw [← div_eq_one, ← map_div, ← map_div]
  exact cls_pull_one (by rw [map_div, div_eq_one, h]) hf

theorem Line.comp_mem_iff {g : Y → X} (hf : X.Reg Y f) (hg : Y.Reg X g)
    (h : Function.RightInverse g f) {L : Y.Line} {s : Y → ℂ} :
    s ∘ f ∈ (X.pull Y f L).Γ ↔ s ∈ L.Γ := by
  refine ⟨fun hs => ?_, fun hs => comp_mem hs hf⟩
  have := comp_mem hs hg
  rw [← pull_comp hf hg, Function.comp_assoc, show f ∘ g = id from funext h, pull_id] at this
  exact this

variable {d : ℕ} {s : X → ℂ}

/-- A tuple of forms representing f where nonzero corresponds to a section. -/
theorem Presents.mem_Γ (hs : X.Presents Y f d s) (hf : X.Reg Y f) :
    s ∈ (X.hyper ^ d / X.pull Y f Y.hyper).Γ := by
  intro x
  let i := Y.lead (f x)
  rw [← (Line.comp_mem (Y.var_mem_Γ i) hf x).mul_iff (Y.var_lead_ne (f x)),
    div_mul_cancel]
  exact X.forms_le_Γ d (hs i) x

theorem Full.presents_iff (h : X.Full) (hf : X.Reg Y f) :
    X.Presents Y f d s ↔ s ∈ (X.hyper ^ d / X.pull Y f Y.hyper).Γ := by
  refine ⟨fun hs => hs.mem_Γ hf, fun hs i => ?_⟩
  have := Line.mul_mem hs (Line.comp_mem (Y.var_mem_Γ i) hf)
  rwa [div_mul_cancel, h.Γ_eq] at this

end SAV.PV
