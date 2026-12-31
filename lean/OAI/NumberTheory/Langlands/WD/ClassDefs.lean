module

public import OAI.NumberTheory.Langlands.WD.Fss
public import OAI.NumberTheory.Langlands.FRep.ClassDefs

/-!
# Isomorphism classes of Weil–Deligne pairs

API parallels FRep.Class. Smallness by coding the possible monodromy
operators when identifying the Weil representation with a representative.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W W' : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (D D' : WD k W)

private def profile (a : FRep.Class k W) (N : Module.End k a.out) : Prop :=
  ∃ f : a.out.Equiv D.r, ∀ x, f (N x) = D.N (f x)

variable (k W) in
/-- Isomorphism classes of Weil–Deligne pairs. -/
def Class : Type := Set.range (profile (k := k) (W := W))

/-- Isomorphism class. -/
def cl : Class k W := ⟨profile D, D, rfl⟩

/-- A representative. -/
def Class.out (x : Class k W) : WD k W := x.2.choose

@[simp] theorem Class.cl_out (x : Class k W) : x.out.cl = x :=
  Subtype.ext x.2.choose_spec

variable {D D'}

private theorem profile_iso (h : D.Iso D') {a : FRep.Class k W} {N : Module.End k a.out} :
    D.profile a N → D'.profile a N := by
  obtain ⟨e⟩ := h
  rintro ⟨f, hf⟩
  exact ⟨f.trans e.r, fun x => (congrArg e (hf x)).trans (e.map_N _)⟩

theorem Iso.cl (h : D.Iso D') : D.cl = D'.cl :=
  Subtype.ext <| funext fun _ => funext fun _ =>
    propext ⟨profile_iso h, profile_iso h.symm⟩

theorem cl_eq_iff : D.cl = D'.cl ↔ D.Iso D' := by
  refine ⟨fun h => ?_, Iso.cl⟩
  have hh : D.profile = D'.profile := congrArg (fun x : Class k W => x.1) h
  obtain ⟨f⟩ := D.r.out_cl
  let N := f.symm.toLinearMap ∘ₗ D.N ∘ₗ f.toLinearMap
  have hN (x) : f (N x) = D.N (f x) := f.apply_symm_apply _
  obtain ⟨g, hg⟩ : D'.profile D.r.cl N := by
    rw [← hh]
    exact ⟨f, hN⟩
  refine ⟨⟨f.symm.trans g, fun x => ?_⟩⟩
  change g (f.symm (D.N x)) = D'.N (g (f.symm x))
  rw [← hg]
  change _ = g (f.symm (D.N (f (f.symm x))))
  rw [f.apply_symm_apply]

theorem out_cl (D : WD k W) : D.cl.out.Iso D :=
  cl_eq_iff.mp D.cl.cl_out

@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem Class.induction {motive : Class k W → Prop} (x : Class k W)
    (cl : ∀ D, motive (cl D)) : motive x :=
  x.cl_out ▸ cl x.out

namespace Class

@[expose] section

variable (x : Class k W)

instance : Zero (Class k W) := ⟨(0 : WD k W).cl⟩
instance : One (Class k W) := ⟨(1 : WD k W).cl⟩
instance : Add (Class k W) := ⟨fun x y => (x.out.prod y.out).cl⟩
instance : Mul (Class k W) := ⟨fun x y => (x.out.tensor y.out).cl⟩

/-- Underlying Weil representation (class). -/
def r : FRep.Class k W := x.out.r.cl

/-- Restriction. -/
def comp (f : W' →* W) (hf : Compatible f) := (x.out.comp f hf).cl

/-- Dual. -/
def dual := x.out.dual.cl

/-- Unramified twist. -/
def unram (a : kˣ) := (x.out.unram a).cl

/-- Tate twist. -/
def tate (b : ℤ) := (x.out.tate b).cl

/-- Frobenius semisimple. -/
def Fss := x.out.Fss

/-- Frobenius semisimplification. -/
def fss := x.out.fss.cl

end

end Class

end OAI.NumberTheory.Langlands.WD
