module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Temper
public import OAI.NumberTheory.Langlands.LatticeModifications.Flywheel
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.FusingFuse

/-!
# Pitch preserved by a battery

Both annual pin cuts thus wrap exactly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slipstream
open scoped Ac Topology
open Filter

variable {I D : Type} {M : Machine I} {o : Office M D} {s : Station I}
variable {E : Battery M} {r : ℝ} (p : Slipstream s o.toViewer E r)
variable {x y : Sheet M.N D}

structure Pair (M : Machine I) (E : Battery M) (x y : Sheet M.N D) where
  via : Via M E x.box y.box
  via_ok : Recut via
  tag : x.tag = y.tag

variable (q : Pair M E x y) (i : I)

private abbrev take (S : Sb (o.obj x.box i)) :=
  (p.pulse q.via i).hom.push ((p.AFy i).sub S)

private theorem at_room (b) :
    take p q i (o.room x b i) = o.room y b i := by
  unfold Office.room
  have : o.rate x b = o.rate y b := by rw [Office.rate,Office.rate,q.tag]
  rw [this]
  exact p.wash _ _ q.via_ok i

private theorem at_depth (S) :
    take p q i (((o.ink i).depth _).push S) =
      ((o.ink i).depth _).push (take p q i S) := by
  have eq (X) : (p.AFy i).map ((o.ink i).depth X) = (o.ink i).depth ((p.AFy i) X) :=
    (p.full i).cylinder_scalar (p.power i) (p.full i).wr _ _
  unfold take
  rw [(show (p.AFy i).Exact from p.travel.exact i).sub_push,eq,← Mor.seq_push, ← Mor.seq_push]
  erw [(o.ink i).natural (p.pulse q.via i).hom]

private theorem at_foot (n) :
    take p q i ((o.ink i).foot _ n) = (o.ink i).foot _ n := by
  induction n with
  | zero =>
    rw [take,Film.foot,Film.force,Mor.range_aid,AF.sub_top,Mor.push_top,Film.foot,
      Film.force,Mor.range_aid]
    exact (p.pulse ..).hom_epic.range
  | succ n ih =>
    have t (X) : (o.ink i).foot X (n+1) =
        ((o.ink i).depth X).push ((o.ink i).foot X n) := by
      rw [Film.foot,Film.force,← Film.natural,Mor.range_seq]
    rw [t, t, at_depth, ih]

private theorem at_cost (S T : Sb (o.obj x.box i)) :
    (o.ink i).ν ((take p q i S).defect (take p q i T)) =
      (o.ink i).ν (S.defect T) * (M.bench i).rank (E i) := by
  let h : (Fuse.single (p.travel.exact i)).Seam (fun _ => o.obj x.box i) (o.obj y.box i) :=
    ⟨p.pulse q.via i⟩
  have j (U) : h.Cut (fun _ => U) (take p q i U) := by
    erw [Fuse.Seam.Cut,Fuse.Seam.cut,Fuse.single_cut]
    rfl
  obtain ⟨a⟩ := (j S).defect_iso (j T)
  exact ((o.ink i).iso a).symm.trans ((p.full i).cylinder_ν (p.power i) _ _)

private theorem amplifies {l : Filter I} {f g h : I → ℝ}
    (hpos : 0 < r) (t : Tendsto h l (𝓝 r)) (e : ∀ i, g i = f i * h i) :
    Tendsto f l (𝓝 0) ↔ Tendsto g l (𝓝 0) := by
  constructor
  · intro w
    simpa using (w.mul t).congr (fun i => (e i).symm)
  · intro w
    have d := w.div t hpos.ne'
    rw [zero_div] at d
    exact d.congr' ((t.eventually (lt_mem_nhds hpos)).mono fun i hi =>
      show g i / h i = f i by rw [e,mul_div_cancel_right₀ _ (show 0 < h i from hi).ne'])

variable [Serre.Available.{0}]

include p q in
private theorem stops (hr : 0 < r) :
    o.Stops s x = o.Stops s y := by
  funext n
  let foot (z : Sheet M.N D) i := (o.ink i).foot (o.obj z.box i) n
  let c z i := (o.ink i).ν ((foot z i).defect (o.room z true i))
  have h z : o.Stops s z n ↔ Tendsto (c z) s.U.f (𝓝 0) :=
    haze.cut_le ..
  rw [h,h]
  refine propext (amplifies hr p.tends (fun i => ?_))
  unfold c foot
  rw [← at_room p q i, ← at_foot p q i, at_cost]

variable (hx : o.Tight s x) (hy : o.Tight s y) (hr : 0 < r)
include p q hx hy hr

theorem pitch :
    o.pitch s x = o.pitch s y := by
  have {a b : ℕ → Prop} (e : a = b) (h : ∃ n, a n) (j : ∃ n, b n) : h.choose = j.choose := by
    cases e; rfl
  rw [Office.pitch,dite_eq_left hx,Office.pitch,dite_eq_left hy]
  exact this (stops p q hr) _ _

theorem wraps (b) :
    (p.pulse q.via i).hom.push ((p.AFy i).sub ((o.pin s x i).cut b)) =
      (o.pin s y i).cut b := by
  change take p q i _ = _
  have sup (S T) : take p q i (S ⊔ T) = take p q i S ⊔ take p q i T := by
    rw [take,(show (p.AFy i).Exact from p.travel.exact i).sub_sup,Mor.push_sup]
  cases b <;>
    simp only [Office.pin,buckle,Pin.cut,sup,at_depth,at_room,at_foot,pitch p q hx hy hr]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slipstream
