module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Pan
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Blend
public import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Blending at a finite stage

On sums over the finite set, an offset arrow acts by
the truncated shifted matrix. The defect of composition
is concentrated on boundary columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

namespace Pan

variable {M : Type} {C : Ac} [Abel C] [Measured C]
variable (F : Pan M) (X Y Z : Rack M C) (p q : M → M)

abbrev tray := bipro fun i : F.s => X i

theorem tray_len (d : ℝ) (h : ∀ i, len C (X i) ≤ d) :
    F.k * len C (F.tray X) ≤ d := by
  rw [tray, Length.apply_bipro]
  change F.mean (fun i => len C (X i)) ≤ d
  rw [← F.mean_const d]
  exact F.mean_mono fun i => h i

open Classical in
def incl (i : M) : Mor (X i) (F.tray X) :=
  if h : i ∈ F.s then bipro.incl (fun j : F.s => X j) ⟨i, h⟩ else 0

def act (f : X.Arrows Y p) : Mor (F.tray X) (F.tray Y) :=
  bipro.desc fun i => f i ≫ₐ F.incl Y (p i)

theorem incl_act (f : X.Arrows Y p) (i : F.s) :
    bipro.incl (fun j : F.s => X j) i ≫ₐ F.act X Y p f =
      f i ≫ₐ F.incl Y (p i) :=
  bipro.incl_desc ..

theorem edge_rk {A : C} (f : Mor (F.tray X) A) (d : ℝ) (h : ∀ i, len C (X i) ≤ d)
    (h0 : ∀ i : F.s, p i ∈ F.s → bipro.incl (fun j : F.s => X j) i ≫ₐ f = 0) :
    F.k * (len C).rk f ≤ F.loss p * d := by
  classical
  let e (i : F.s) : Mor (X i) (X i) := if p i ∈ F.s then 0 else aid _
  have hf : bipro.map e ≫ₐ f = f := by
    refine bipro.ext_out fun i => ?_
    rw [bipro.incl_map_seq]
    by_cases hi : p i ∈ F.s
    · rw [h0 i hi, Mor.seq_zero]
    · rw [show e i = aid _ from ite_eq_right hi, Mor.aid_seq]
  rw [← hf]
  apply le_trans (mul_le_mul_of_nonneg_left ((len C).rk_seq_le_left ..) F.pos.le)
  rw [Length.rk_bipro_map]
  exact F.edge_bound p (fun i => (len C).rk (e i)) _
    (fun i hi => by simp [e, hi]) (fun i _ => ((len C).rk_le_src _).trans (h i))

theorem seq_error (f : X.Arrows Y p) (g : Y.Arrows Z q)
    (d : ℝ) (h : ∀ i, len C (X i) ≤ d) :
    F.k * (len C).rk ((F.act X Y p f ≫ₐ F.act Y Z q g) -
      F.act X Z (fun i => q (p i)) (fun i => f i ≫ₐ g (p i))) ≤ F.loss p * d := by
  refine F.edge_rk X p _ d h fun i hi => ?_
  rw [Mor.seq_sub, ← Mor.seq_assoc, incl_act, incl_act,
    Mor.seq_assoc, incl, dite_eq_left hi, incl_act, Mor.seq_assoc]
  exact sub_self _

theorem act_id (f : X.Arrows Y (fun i => i)) :
    F.act X Y (fun i => i) f = bipro.map (fun i : F.s => f i) :=
  bipro.ext_out fun i => by rw [incl_act, bipro.incl_map, incl, dite_eq_left i.property]

theorem act_aid :
    F.act X X (fun i => i) (fun _ => aid _) = aid _ := by
  rw [act_id]
  exact bipro.map_aid _

def sub : BoundedLatticeHom X.Subs (Sb (F.tray X)) where
  toFun S := Sb.prodPi fun i : F.s => S i
  map_top' := Sb.prodPi_top _
  map_bot' := Sb.prodPi_bot _
  map_inf' S U := Sb.prodPi_inf (fun i : F.s => S i) (fun i => U i)
  map_sup' S U := Sb.prodPi_sup (fun i : F.s => S i) (fun i => U i)

theorem ker_id (f) :
    (F.act X Y (fun i => i) f).ker = F.sub X (fun i => (f i).ker) := by
  rw [act_id]
  exact bipro.ker_map _

theorem push_id (f S) :
    (F.act X Y (fun i => i) f).push (F.sub X S) = F.sub Y (fun i => (f i).push (S i)) := by
  rw [act_id]
  exact bipro.push_prodPi _ _

theorem sub_mean (S) :
    F.k * (len C).sb (F.sub X S) = F.mean (fun i => (len C).sb (S i)) :=
  congrArg (F.k * ·) ((len C).sb_prodPi _)

theorem compare (S : X.Subs) (U : Y.Subs) (d : ℝ)
    (h : ∀ i, (len C).sb (S i) ≤ (len C).sb (U i) + d) :
    F.k * (len C).sb (F.sub X S) ≤ F.k * (len C).sb (F.sub Y U) + d := by
  rw [sub_mean, sub_mean, ← F.mean_const d, ← mean_add]
  exact F.mean_mono fun i => h i

end Pan
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
