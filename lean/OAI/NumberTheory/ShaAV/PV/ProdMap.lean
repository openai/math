module
public import OAI.NumberTheory.ShaAV.PV.Morphisms
public import OAI.NumberTheory.ShaAV.PV.Product

/-! # Morphisms into products -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

variable (X Y : PV)

theorem reg_fst : (X.prod Y).Reg X Prod.fst := by
  intro z
  refine ⟨1,Y.var (Y.lead z.2) ∘ Prod.snd, ?_, fun i => ?_⟩
  · simp [var]
  · rw [mul_comm]; exact (X.prod Y).var_mem (toLex (i,Y.lead z.2))

theorem reg_snd : (X.prod Y).Reg Y Prod.snd := by
  intro z
  refine ⟨1,X.var (X.lead z.1) ∘ Prod.fst, ?_, fun i => ?_⟩
  · simp [var]
  · exact (X.prod Y).var_mem (toLex (X.lead z.1,i))

variable {X Y} {Z : PV}

theorem Reg.pair {φ : Z → X} {ψ : Z → Y} (h : Z.Reg X φ) (k : Z.Reg Y ψ) :
    Z.Reg (X.prod Y) (fun z => (φ z, ψ z)) := by
  intro z
  obtain ⟨d,g,hx,hg⟩ := h z
  obtain ⟨e,t,kx,ht⟩ := k z
  refine ⟨d+e,g*t,mul_ne_zero hx kx,fun ij => ?_⟩
  change g * t * ((X.var (ofLex ij).1 ∘ φ) * (Y.var (ofLex ij).2 ∘ ψ)) ∈ _
  rw [mul_mul_mul_comm]
  exact Z.mul_mem (hg _) (ht _)


theorem Reg.fst {φ : Z → X.prod Y} (h : Z.Reg (X.prod Y) φ) :
    Z.Reg X (fun z => (φ z).1) :=
  (X.reg_fst Y).comp h

theorem Reg.snd {φ : Z → X.prod Y} (h : Z.Reg (X.prod Y) φ) :
    Z.Reg Y (fun z => (φ z).2) :=
  (X.reg_snd Y).comp h

theorem Reg.isClosed_graph {φ : X → Y} (h : X.Reg Y φ) :
    (X.prod Y).IsClosed {z | φ z.1 = z.2} :=
  (h.comp (X.reg_fst Y)).isClosed_eq (X.reg_snd Y)
