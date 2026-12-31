module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.TesterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeTools.Tools
public import OAI.NumberTheory.Langlands.CubeGap
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Linarith

/-!
# Shade costs

Cost ν on the inclusion defect of two cuts can be computed by lengths here.
In particular a projection of a wide object to an (included) narrow one
preserves the inclusion defect provided the target cut contains the kernel
and cuts match.

Also record how to compute a cost at the *inner* cut: if the target lies
in the kernel of τ, the cost decomposes into the inclusion defect in the
kernel and an error from the deep image. This will let us handle joint
injectivity tests without a loss growing in the width ratio.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade

open scoped Ac

section

variable {C : Ac} [Abel C] [Measured C] {X Y : C}

def loss (U V : Sb X) : ℝ := len C (U.defect V)

lemma loss_inf (U V : Sb X) :
    loss U V = (len C).sb U - (len C).sb (U ⊓ V) := by
  have h := (len C).sb_push_add V.proj U
  rw [V.ker_proj] at h
  exact eq_sub_of_add_eq h

lemma loss_sup (U V : Sb X) :
    loss U V = (len C).sb (U ⊔ V) - (len C).sb V := by
  rw [loss_inf]
  linarith [(len C).modular U V]

lemma loss_push {V : Sb X} (f : Mor X Y) (h : f.ker ≤ V) (U : Sb X) :
    loss (f.push U) (f.push V) = loss U V := by
  rw [loss_sup, loss_sup, ← f.push_sup]
  have a := (len C).sb_push_add f V
  have b := (len C).sb_push_add f (U ⊔ V)
  rw [inf_eq_right.mpr h] at a
  rw [inf_eq_right.mpr (h.trans le_sup_right)] at b
  linarith

end

variable {B : Bench}

section
variable (p : Lamp B) {X Y : p.C}

lemma nat {C : Ac.{0}} (a : Scalar C) {X Y : C} (f : Mor X Y) :
    f ≫ₐ a.app _ = a.app _ ≫ₐ f := a.natural f

private lemma sb_deep (U : Sb X) :
    (len p.C).sb (p.deep U.obj) = (len p.C).sb ((p.τ.app X).push U) := by
  rw [← (len p.C).sb_push_monic U.incl_monic, deep, ← Mor.range_seq,
    ← nat, Mor.range_seq, U.range_incl]

lemma cost (U V : Sb X) :
    p.ν (U.defect V) = p.factor * (loss U V - loss ((p.τ.app _).push U) V) := by
  let W := V.proj.push U
  have h := (len p.C).sb_add_quot (p.deep W.obj)
  rw [sb_deep, ← Mor.seq_push, nat p.τ V.proj, Mor.seq_push] at h
  rw [ν]
  congr 1
  exact eq_sub_of_add_eq' h

lemma cost_push {V : Sb X} (f : Mor X Y) (h : f.ker ≤ V) (U : Sb X) :
    p.ν ((f.push U).defect (f.push V)) = p.ν (U.defect V) := by
  rw [cost, cost, loss_push _ h, ← Mor.seq_push, nat p.τ f, Mor.seq_push,
    loss_push _ h]

lemma cost_of_zero (h : p.τ.app X = 0) (U V : Sb X) :
    p.ν (U.defect V) = p.factor * loss U V := by
  simp [cost,h,loss_inf]

lemma cost_of_le {U V : Sb X} (h : U ≤ V) : p.ν (U.defect V) = 0 := by
  rw [cost, loss_inf, inf_eq_left.mpr h, loss_inf]
  have hu : (p.τ.app _).push U ≤ V := by
    refine le_trans ?_ h
    rw [← U.range_incl, ← Mor.range_seq, nat p.τ U.incl, Mor.range_seq]
    exact Mor.push_le_range ..
  rw [inf_eq_left.mpr hu]
  simp

lemma cost_of_inside {V : Sb X} (h : V ≤ (p.τ.app X).ker) (U : Sb X) :
    p.ν (U.defect V) =
      p.ν ((U ⊓ (p.τ.app X).ker).defect V) +
      p.factor * (len p.C).sb ((p.τ.app _).push U ⊓ V) := by
  have h0 : (p.τ.app X).push (U ⊓ (p.τ.app X).ker) = ⊥ := by
    apply bot_unique
    rw [Mor.push_le_iff,Mor.pull_bot]; exact inf_le_right
  rw [cost, cost, ← mul_add, h0]
  congr 1
  simp only [loss_inf, inf_assoc, inf_eq_right.mpr h, bot_inf_eq]
  linarith [(len p.C).sb_push_add (p.τ.app X) U]

lemma cost_inside_bot {U : Sb X} (h : U ≤ (p.τ.app X).ker) :
    p.ν (U.defect ⊥) = p.factor * (len p.C).sb U := by
  have h0 : (p.τ.app X).push U = ⊥ := bot_unique (by rw [Mor.push_le_iff,Mor.pull_bot]; exact h)
  simp [cost, h0, loss_inf]

lemma cost_nonneg (X : p.C) : 0 ≤ p.ν X := mul_nonneg p.pos.le ((len _).nonneg _)

end

variable {p q : Lamp B} {S : Shade p q} (H : S.Sound)
include H

lemma Sound.sb_sub {X : q.C} (u : Sb X) :
    p.factor * (len p.C).sb (S.incl.sub u) = q.factor * (len q.C).sb u := by
  change p.factor * (len p.C).rk (S.incl.map u.incl) = _
  rw [(len p.C).rk_monic (H.exact.map_monic u.incl_monic), H.length]
  rfl

lemma Sound.cost_sub {X : q.C} (u v : Sb X) :
    p.ν ((S.incl.sub u).defect (S.incl.sub v)) = q.ν (u.defect v) := by
  rw [cost_of_zero _ (H.kills X), cost_of_zero _ (H.zero X), loss_inf, loss_inf,
    ← H.exact.sub_inf, mul_sub, mul_sub, H.sb_sub, H.sb_sub]

lemma Sound.cost_reduce {X : p.C} {Y : q.C} (f : Mor X (S.incl Y))
    {U V : Sb X} {u v : Sb Y} (a : f.push U = S.incl.sub u)
    (b : f.push V = S.incl.sub v) (h : f.ker ≤ V) :
    p.ν (U.defect V) = q.ν (u.defect v) := by
  rw [← cost_push _ f h, a,b, H.cost_sub]

lemma Reduces.ν_defect {X} {U V : p.Cut X} {u v : q.Cut X}
    (a : S.Reduces U u) (b : S.Matches V v) :
    p.ν (U.defect V) = q.ν (u.defect v) :=
  H.cost_reduce _ a (b.reduces H) (by rw [H.ker]; exact b.deep_le H)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade

/-!
# Passing the shade through a cube

A pair of sheaves of cuts in a raw cube, with edges on the bench.
If the cuts match under shade at all vertices, the layer defect costs
are equal. Indeed the calculation of the defect is unchanged after
projection to the narrow cube.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade

open scoped Ac
open Cube

variable {B : Bench} {p q : Lamp B} {S : Shade p q} (H : S.Sound)

section
variable {I J : Type} [Finite I] [Finite J]

def redPi (S : Shade p q) (X : I → B.N) :
    Mor (bipro fun i => p.eval (X i)) (S.incl (bipro fun i => q.eval (X i))) :=
  bipro.map (fun i => S.reduce (X i)) ≫ₐ (S.incl.biproIso _).inv

include H in
lemma Sound.redPi_epic (X : I → B.N) : (S.redPi X).Epic := by
  unfold redPi
  exact ((bipro.epic_map_iff _).mpr (fun i => H.epic _)).seq (IsoA.inv_epic _)

lemma redPi_matches {X : I → B.N} {U : ∀ i, p.Cut (X i)} {u : ∀ i, q.Cut (X i)}
    (a : ∀ i, S.Matches (U i) (u i)) :
    (S.redPi X).pull (S.incl.sub (Sb.prodPi u)) = Sb.prodPi U := by
  rw [redPi, Mor.seq_pull, ← IsoA.push_eq_pull, AF.sub_prodPi, bipro.pull_prodPi]
  exact congrArg Sb.prodPi (funext fun i => (a i).symm)

lemma redPi_seq {X : I → B.N} {Y : J → B.N}
    (F : Mor (bipro fun i => p.eval (X i)) (bipro fun j => p.eval (Y j)))
    (f : Mor (bipro fun i => q.eval (X i)) (bipro fun j => q.eval (Y j)))
    (h : ∀ j i, bipro.entry F j i ≫ₐ S.reduce (Y j) =
      S.reduce (X i) ≫ₐ S.incl.map (bipro.entry f j i)) :
    F ≫ₐ S.redPi Y = S.redPi X ≫ₐ S.incl.map f := by
  unfold redPi
  rw [← Mor.seq_assoc, eq_comm, ← IsoA.seq_hom_eq_iff, eq_comm, Mor.seq_assoc, Mor.seq_assoc]
  apply bipro.ext
  intro j i
  rw [bipro.entry_seq_map, bipro.entry_map_seq, AF.biproIso_entry, h]

end

variable {n : ℕ} (X : Vtx n → B.N)
variable (F : ∀ s t, Edge s t → Mor (p.eval (X s)) (p.eval (X t)))
variable (f : ∀ s t, Edge s t → Mor (q.eval (X s)) (q.eval (X t)))

lemma redPi_diff
    (h : ∀ s t e, F s t e ≫ₐ S.reduce (X t) =
      S.reduce (X s) ≫ₐ S.incl.map (f s t e)) (k) :
    diff _ F k ≫ₐ S.redPi (fun t : Layer n (k+1) => X t) =
      S.redPi (fun s : Layer n k => X s) ≫ₐ S.incl.map (diff _ f k) := by
  apply redPi_seq
  intro t s
  rw [entry_diff, entry_diff]
  by_cases he : Edge s.val t.val
  · rw [inc_edge he, inc_edge he]
    rcases mul_self_eq_one_iff.mp he.sign_sq with hp|hp <;> simp [hp,h]
  · simp [inc_zero he]

include H in
lemma Sound.ν_gap {P Q : ∀ s, p.Cut (X s)} {U V : ∀ s, q.Cut (X s)}
    (h : ∀ s t e, F s t e ≫ₐ S.reduce (X t) =
      S.reduce (X s) ≫ₐ S.incl.map (f s t e))
    (hp : ∀ s, S.Matches (P s) (U s)) (hq : ∀ s, S.Matches (Q s) (V s))
    (k : ℕ) :
    p.ν (gap _ F P Q k) = q.ν (gap _ f U V k) := by
  let L (k : ℕ) := S.redPi (fun s : Layer n k => X s)
  have ep (k) : (L k).Epic := H.redPi_epic _
  have nat (k) : diff _ F k ≫ₐ L (k+1) = L k ≫ₐ S.incl.map (diff _ f k) :=
    redPi_diff X F f h k
  have pa (k) : layerCut _ P k = (L k).pull (S.incl.sub (layerCut _ U k)) :=
    (redPi_matches (fun _ => hp _)).symm
  have qa (k) : layerCut _ Q k = (L k).pull (S.incl.sub (layerCut _ V k)) :=
    (redPi_matches (fun _ => hq _)).symm
  apply H.cost_reduce (L k)
  · rw [demand, pa, qa, ← Mor.seq_pull, nat, Mor.seq_pull, ← H.exact.sub_pull,
      ← Mor.pull_inf, (ep k).push_pull, ← H.exact.sub_inf]
    rfl
  · cases k with
    | zero => rw [supply, qa, (ep _).push_pull]; rfl
    | succ k =>
      rw [supply, Mor.push_sup, qa, (ep _).push_pull, ← Mor.seq_push, nat,
        Mor.seq_push, pa, (ep _).push_pull, ← H.exact.sub_push, ← H.exact.sub_sup]
      rfl
  · have hq' : (L k).ker ≤ layerCut _ Q k := by rw [qa]; exact Mor.ker_le_pull ..
    cases k with
    | zero => exact hq'
    | succ k => exact hq'.trans le_sup_left

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade

/-! # Whiskering and rectangles under shade -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade

open scoped Ac

variable {B : Bench} {p q : Lamp B} {S : Shade p q}
variable (H : S.Sound)
include H

variable {X Y : B.N} {U V : p.Cut X} {u v : q.Cut X}

lemma Reduces.free (a : S.Reduces U u) (h : p.Free U) :
    q.Free u := by
  intro r hr
  obtain ⟨f,hf,hf'⟩ := h r hr
  exact ⟨f,a.cover H f hf,hf'⟩

variable [ShadeTools]

lemma Reduces.wr (a : S.Reduces U u) (Y : B.N) :
    S.Reduces (p.wr U Y) (q.wr u Y) := by
  obtain ⟨f,hf⟩ := ShadeTools.cover H.wide U
  rw [← a.cover H f hf, ← hf, ShadeTools.wr_range H.wide, ShadeTools.wr_range H.narrow]
  exact H.reduces_range _

lemma Matches.wr (a : S.Matches U u) (Y : B.N) :
    S.Matches (p.wr U Y) (q.wr u Y) := by
  refine ((a.reduces H).wr H Y).matches_of_deep_le H ?_
  rw [← ShadeTools.wr_deep H.wide]
  exact ShadeTools.wr_mono H.wide (a.deep_le H) Y

lemma Reduces.rectangle {V : p.Cut Y} {v : q.Cut Y}
    (a : S.Reduces U u) (b : S.Reduces V v) (h : p.Free U) :
    S.Reduces (p.rectangle U V) (q.rectangle u v) := by
  obtain ⟨f,hf⟩ := ShadeTools.cover H.wide V
  rw [← b.cover H f hf, ← hf, ShadeTools.rectangle_cover H.wide h,
    ShadeTools.rectangle_cover H.narrow (a.free H h)]
  exact (a.wr H Y).push H _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade
