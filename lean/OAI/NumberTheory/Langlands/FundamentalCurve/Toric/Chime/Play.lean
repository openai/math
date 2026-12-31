module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.MildCeiling
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSPack
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Support.SupportOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot.ShotZip
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRoof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSHeat

/-!
# Words in chimes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
variable {N P : ℕ}
variable {rep : ι → Fin N → Fin N}

namespace Chime

open Optimization.Langlands
open Link BS
variable (base x y : Chime R rel N)
variable {x y} {v u : ℝ}

private def Play (p : Bank R rel) (P : ℕ) (rep : ι → Fin N → Fin N)
    (v b : ℝ) (F : BS A) (G : Fin N → BS A) :=
  ∃ (z : Chime R rel N) (E : Reg R) (F' : BS (E ⊗ᵣ z.a))
    (e : Link A (E ⊗ᵣ z.a ⊗ᵣ z.z)),
    z.Good P rep ∧ Word base z ∧ z.time = b ∧
    z.Mild P rep F' ∧ Support p z.cell F' (z.time*v) ∧
    F.mv e = z.root.see F' ∧ ∀ j, (G j).mv e = (z.tip j).see F'

variable {base} {F : BS A} {G : Fin N → BS A} {F' : BS B} {G' : Fin N → BS B} {b c : ℝ}

private lemma Play.heat [NeZero N] (h : Play base p P rep v b F G)
    (t : b ≤ Thermal.horizon P) (k : Ceiling base p P rep v) :
    F.heat (roof G) 1 ≤ Real.exp (b/2 + P) := by
  obtain ⟨z,_,_,e,g,a,rfl,m,s,f,f'⟩ := h
  rw [← heat_mv _ _ e, mv_roof, f, funext f']
  exact k g a t m s

private lemma Play.initial (h : Play base p P rep v b F G) :
    Play base p P rep v b ((0 : BS 1) ⊗ₛ F) (fun j => (0 : BS 1) ⊗ₛ G j) := by
  obtain ⟨z,_,_,e,g,a,t,m,s,f,f'⟩ := h
  exact ⟨_,_,_,unitL A ≫ᵢ e,g,a,t,m,s, by rw [mv_seq, mv_unitL, f],
    fun j => by rw [mv_seq, mv_unitL, f']⟩

variable [Fintype ι] (api : AdmitEstimates p)
include api

private lemma Play.tensor (h : Play base p P rep v b F G)
    (h' : Play base p P rep v c F' G') :
    Play base p P rep v (b+c) (F ⊗ₛ F') (fun j => G j ⊗ₛ G' j) := by
  obtain ⟨x,C,X,e,g,a,rfl,m,s,f,k⟩ := h
  obtain ⟨y,D,Y,e',g',a',rfl,m',s',f',k'⟩ := h'
  refine ⟨x.zip y, _, X.zip Y,
    (e ⊗ᵢ e') ≫ᵢ weave .. ≫ᵢ (weave x.a x.z y.a y.z).before (C ⊗ᵣ D),
    g.zip g', a.zip a', g.time_zip y, m.zip g m', ?_, ?_, ?_⟩
  · rw [g.time_zip, add_mul]
    exact s.zip api g.legal g'.legal s'
  · rw [mv_seq, mv_seq, mv_tensor, f, f', zip_root, Shot.see_zip]; rfl
  · intro j
    rw [mv_seq, mv_seq, mv_tensor, k, k', zip_tip, Shot.see_zip]; rfl

private lemma play_word (w : List ℝ)
    (h : ∀ t ∈ w, Play base p P rep v (t^2) (F.scale t) (fun j => (G j).scale t))
    (ne : w ≠ []) :
    Play base p P rep v (Thermal.clock w) (word F w) (fun j => word (G j) w) := by
  induction w with
  | nil => contradiction
  | cons t w ih =>
    have q := h t (by simp)
    by_cases z : w = []
    · subst w
      rw [show Thermal.clock [t] = t^2 by simp [Thermal.clock]]
      exact q.initial
    · rw [show Thermal.clock (t :: w) = Thermal.clock w + t^2 by simp [Thermal.clock, add_comm]]
      have b := ih (fun s ms => h s (by simp [ms])) z
      exact b.tensor api q

lemma word_heat [NeZero N] [Nonempty ι] (s : Size P rep)
    (g : x.Good P rep) (e : Word base x) (t : x.time = 1)
    {X : BS (A ⊗ᵣ x.a)} (a : Admit p x.cell X) (l : Support p x.cell X v)
    (k : Ceiling base p P rep v) :
    ∃ η > (0:ℝ), ∀ w : List ℝ, (∀ r ∈ w, r ∈ Set.Icc 0 η) →
      Thermal.clock w ≤ Thermal.horizon P →
      ((x.root.see X).word w).heat (roof (fun j => ((x.tip j).see X).word w)) 1 ≤
        Real.exp (Thermal.clock w / 2 + P) := by
  obtain ⟨η, pos, m⟩ := mild api s g a t
  refine ⟨η,pos,fun w hw b => ?_⟩
  by_cases z : w = []
  · subst w
    simp [word, roof_const, zero_heat, Thermal.clock, Real.one_le_exp_iff]
  refine (play_word api w ?_ z).heat b k
  intro r hr
  have p := (hw r hr).1
  have c : (x.scale r).time = r ^ 2 := by rw [time_scale _ p, t, mul_one]
  refine ⟨x.scale r,A,X.scale r,refl _,g.scale p,e.scale p,c,m r (hw r hr), ?_, ?_, ?_⟩
  · rw [c]
    exact l.scale p
  · rw [mv_refl, Shot.scale_see, scale_root]
  · intro j
    simp only [mv_refl, Shot.scale_see, scale_tip]

end Chime
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
