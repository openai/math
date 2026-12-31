module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System.Valid.FiberCoherent
public import OAI.NumberTheory.Langlands.EN.Print.PrintPull
public import OAI.NumberTheory.Langlands.PhysSG.PhysRefinement
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Act
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Refinement agreement, even as state geometries

The payload agreement under refinement is in `ArithmeticIntersections.Persistence.Power`. Here make
explicit also full identification between state spaces including split.
`Persistence.System.Valid.reblock`. Via the refinement isos
(which are natural and obey a tower law). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped SG

section rename
namespace EN
open Geo

/-- An identification of states respecting all the Geo operations.
Also preserves segments (`Embed.map_interp`). -/
structure Tie {K : LabelKit} (G H : Geo K) extends G.Embed H where
  onto (A) : Function.Surjective (app (A := A))
  respective (A) : rate G A = rate H A
  lon {A} (x : State G A) : EN.lon (app x) = EN.lon x
  warm {A} (x : State G A) (t : ℝ) : app (EN.warm x t) = EN.warm (app x) t
  split {A B : Lab K} (x : State G (A.prod B)) :
    EN.split (app x) = (app (EN.split x).1, app (EN.split x).2)

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {K : LabelKit} {G H : Geo K}
    {F F' : SGFun K.groupoid (Row.core C)} {t : PosReal}
    (P : Print G S F t) (Q : Print H S F' t)

theorem Print.tie (i : SGNat F F')
    (forth : ∀ {A} (x : State G A), S.act (i.app A) (P x) ∈ Set.range Q.app)
    (back : ∀ {A} (y : State H A), S.act (i.symm.app A) (Q y) ∈ Set.range P.app)
    (line : ∀ A, S.act (i.app A) (P.line A 1) = Q.line A 1) :
    ∃ e : Tie G H, ∀ {A} (x : State G A), Q (e.app x) = S.act (i.app A) (P x) := by
  choose f hf using @forth
  have f0 (A) : f (0 : State G A) = 0 := by
    rw [← Q.inj, hf, Q.map_zero, P.map_zero, S.act_zero]
  have d {A} (x y : State G A) : dist (f x) (f y) = dist x y := by
    refine mul_left_cancel₀ (Real.sqrt_pos.2 t.prop).ne' ?_
    rw [← Q.dist_eq, ← P.dist_eq, hf, hf, S.dist_act]
  have a (A) : f (anchor G A 1) = anchor H A 1 := by
    rw [← Q.inj, hf]
    exact line A
  have r (A) : rate G A = rate H A := by
    rw [rate_eq, rate_eq, ← a, ← d (anchor G A 1), f0]
  have l {A} (x : State G A) : lon (f x) = lon x := by
    have e := dist_anchor_sq (f x) 1
    rw [← a, d, dist_anchor_sq, ← f0, d, r] at e
    linarith
  have m {A B} (x : State G A) (y : State G B) : f (x ⊗ₑ y) = f x ⊗ₑ f y := by
    rw [← Q.inj, hf, P.map_tens, Q.map_tens, hf, hf, ← S.act_mul,
      ← S.act_trans, ← S.act_trans]
    congr 1
    exact i.mul A B
  have surj (A) : Function.Surjective (fun x : State G A => f x) := by
    intro y
    obtain ⟨x,hx⟩ := back y
    refine ⟨x, ?_⟩
    rw [← Q.inj, hf, hx]
    exact S.act_symm_act (i.symm.app A) _
  refine ⟨⟨⟨f,f0,?_,m,fun _ => isometry_iff_dist_eq.mpr d⟩,surj,r,l,?_,?_⟩,hf⟩
  · intro A B g x
    rw [← Q.inj, hf, P.map_push, Q.map_push, hf, ← S.act_trans, ← S.act_trans]
    congr 1
    exact i.natural g
  · intro A x u
    have e := dist_warm_sq x (warm x u) u
    have b := dist_warm_sq (f x) (f (warm x u)) u
    rw [d,l,l,← r,← e] at b
    symm
    simpa using b
  · intro A B x
    apply split_eq_of_min
    intro a b
    obtain ⟨a,rfl⟩ := surj _ a
    obtain ⟨b,rfl⟩ := surj _ b
    rw [← m, ← m, d, d]
    exact splitProj_min ..

end EN
end rename

namespace PhysSG

/-- Monoidal natural refinement in any target, from `Gs`. -/
def reblock {G : SG} (Gs : SGFun PhysSG G) {k a w} (h : RateCopies k a w) :
    SGNat ((slot w).seq Gs) ((slotCopies k).sg.seq ((slot a).seq Gs)) where
  app X := Gs.map (unpack h X)
  natural f := by
    simp only [SGFun.seq_map, ← Gs.map_seq]
    exact congrArg Gs.map (unpack_gate h f)
  mul _ _ := by
    simp only [SGFun.seq_mul, SGFun.seq_map, GA.seq_assoc]
    rw [ra₉% Gs.mul_nat]
    simp only [← Gs.map_seq]
    congr 2
    exact unpack_mul h _ _
  unit := by
    simp only [SGFun.seq_unit, SGFun.seq_map, GA.seq_assoc, ← Gs.map_seq]
    congr 2
    exact unpack_unit h

variable {G : SG} (Gs : SGFun PhysSG G)

lemma reblock_one (a A) :
    (reblock Gs (.refl a)).app A = ((slot a).seq Gs).map (slotCopies.one A) :=
  congrArg Gs.map (unpack_one a A)

lemma reblock_trans {m k a b w} (h : RateCopies m a b) (g : RateCopies k b w) (A) :
    (reblock Gs g).app A ≫₉ (reblock Gs h).app (slotCopies k A) =
      (reblock Gs (h.trans g)).app A ≫₉ ((slot a).seq Gs).map (slotCopies.nest m k A) := by
  simp only [reblock, SGFun.seq_map, ← Gs.map_seq]
  rw [unpack_trans]

end PhysSG

namespace ArithmeticIntersections.Persistence.System.Valid
open EN Arith PhysSG

variable {B : Base} [HaveSun] [Full B.R] {T : Meters.Script finiteKit}
    {D : System B T} {r} (h : D.Valid r) (p : Nat.Primes)
include h

/-- Refinement state-space identification acts on all operations. Pull
along `slotCopies` is just relabeling. E.g. tensor and split have
the shuffle inserted for identifying k copies of a pair with the
pair of lists; cf. `EN.repeated_tens` and `EN.split_repeated₂`. -/
theorem reblock {k a w} (g : RateCopies k a w) :
    ∃ e : Tie (D.states w p).loc ((D.states a p).loc.pull (slotCopies k)),
    ∃ f : ∀ ω, Tie ((D.states w p).fiber ω) (((D.states a p).fiber ω).pull (slotCopies k)),
      (∀ {A} (x : State _ A), (D.states a p).rep (repeated (e.app x)) =
        (B.prime p).system.act (D.regs.iso (unpack g A)) ((D.states w p).rep x)) ∧
      (∀ ω {A} (x : State _ A), (D.states a p).image ω (repeated ((f ω).app x)) =
        ω.system.act (D.regs.iso (unpack g A)) ((D.states w p).image ω x)) ∧
      (∀ {A} (x : State _ A),
        (D.states w p).reg x ↔ (D.states a p).reg (repeated (e.app x))) ∧
      (∀ ω {A} (x : State _ A), (D.states w p).reg x →
        (D.states a p).eval ω (repeated (e.app x)) =
          repeated ((f ω).app ((D.states w p).eval ω x))) := by
  let F := PhysSG.reblock D.regs.toSGFun g
  have anchor A :
      (B.prime p).system.act (D.regs.iso (unpack g A)) (((D.run w).casting p).anchor A 1) =
        ((D.run a).casting p).anchor (slotCopies k A) 1 := by
    change (B.prime p).system.act _ ((B.prime p).canSun ((D.run w).line A 1)) = _
    rw [← (B.prime p).canSun.map_act, h.coherent.line]
    rfl
  have good A : (B.prime p).sections.Good (((D.run w).casting p).anchor A 1) := by
    rw [h.line]
    exact (h.states w p).sections _ ((h.states w p).good.reg_warm _
      ((h.states w p).good.reg_zero _))
  have anchorAt (ω : (B.prime p).Eval) A :
      ω.system.act (D.regs.iso (unpack g A)) (((D.states w p).image ω).line A 1) =
        ((D.states a p).image ω).line (slotCopies k A) 1 := by
    rw [← h.eval_line, ← (good A).rep_act, anchor, h.eval_line]
  simp_rw [h.line] at anchor
  obtain ⟨e,he⟩ := Print.tie (D.states w p).rep ((D.states a p).rep.pull (slotCopies k)) F
    (fun {A} x => h.act_integrated (unpack g A) ⟨x,rfl⟩)
    (fun {A} y => by
      have b := h.act_integrated (p := p) (unpack g A).inv
        (x := (D.states a p).rep (repeated y)) ⟨_,rfl⟩
      rwa [D.regs.iso_inv] at b) anchor
  choose f hf using fun ω => Print.tie ((D.states w p).image ω)
    (((D.states a p).image ω).pull (slotCopies k)) F
    (fun {A} x => h.act_evaluated (unpack g A) ⟨x,rfl⟩)
    (fun {A} y => by
      have b := h.act_evaluated (ω := ω) (unpack g A).inv
        (x := (D.states a p).image ω (repeated y)) ⟨_,rfl⟩
      rwa [D.regs.iso_inv] at b) (anchorAt ω)
  change ∀ {A} (x : State _ A), (D.states a p).rep (repeated (e.app x)) =
    (B.prime p).system.act (D.regs.iso (unpack g A)) ((D.states w p).rep x) at he
  have reg {A} (x : State _ A) :
      (D.states w p).reg x ↔ (D.states a p).reg (repeated (e.app x)) := by
    constructor
    · intro hx
      obtain ⟨y,hy,hy'⟩ := h.coherent.regular p (unpack g A) ⟨x,hx,rfl⟩
      rw [← he, Print.inj] at hy'
      exact hy' ▸ hy
    · intro hx
      obtain ⟨y,hy,hy'⟩ := h.coherent.regular p (unpack g A).inv ⟨_,hx,rfl⟩
      rw [he, D.regs.iso_inv, LMS.act_symm_act, Print.inj] at hy'
      exact hy' ▸ hy
  refine ⟨e,f,he,hf,reg,?_⟩
  intro ω A x hx
  rw [← ((D.states a p).image ω).inj, ← (h.states a p).eval _ _ ((reg x).mp hx),
    he, ((h.states w p).sections x hx).rep_act, (h.states w p).eval _ _ hx]
  exact (hf ..).symm

end ArithmeticIntersections.Persistence.System.Valid
end OAI.NumberTheory.Langlands
