module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastWire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Preview

/-!
# Solution fee and casting

The solution fee under through-stamp booking equals the caster's
solution fee multiplied by the spectator rank. Over a normalized
stamp this means reader solution implies raw preview.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Supply Filter

namespace TestCase

variable {I D : Type} {M : Machine I} [AddCommGroup D] {i : I}
variable (x : TestCase M D) (d : x.Fresh i)

/-- Spectator seam. -/
def skein (v : Viewer M) (w : (v.lamp i).eye.Power) (p) :
    (Fuse.single (w.scales (x.stamp.aux i)).exact).Seam
      (fun _ => v.obj (x.short p) i) (v.obj (x.long p) i) :=
  ⟨x.unwind d v w p⟩

theorem skein_map (v : Viewer M) (w : (v.lamp i).eye.Power) {p q} (f : MX M p q) :
    (x.skein d v w p).Arrow (x.skein d v w q)
      (fun _ => v.map (f.wl (x.caster.sheet M).box) i)
      (v.map (f.wl x.ctx.sheet.box) i) := by
  rw [Fuse.Seam.arrow_iff]
  exact (x.unwind_map d v w f).symm

theorem skein_claim (v : Viewer M) (w : (v.lamp i).eye.Power) (g : (v.lamp i).Bright)
    (P : Plate v.lamp) {p} (r : Receipts M (x.short p)) :
    (x.skein d v w p).Cut (fun _ => P.claim r i) (P.claim (x.dress r) i) := by
  rw [Fuse.Seam.Cut,Fuse.Seam.cut,Fuse.single_cut]
  exact x.unwind_claim d v w g P r

theorem skein_cost (v : Viewer M) (w : (v.lamp i).eye.Power) (g : (v.lamp i).Full)
    {p S T S' T'} (s : (x.skein d v w p).Cut (fun _ => S) S')
    (t : (x.skein d v w p).Cut (fun _ => T) T') :
    (v.lamp i).ν (S'.defect T') =
      (v.lamp i).ν (S.defect T) * (M.bench i).rank (x.stamp.aux i) := by
  obtain ⟨e⟩ := s.defect_iso t
  exact ((v.lamp i).film.iso e).symm.trans (g.cylinder_ν w _ _)

variable (o : Office M D) (w : (o.lamp i).eye.Power)

theorem skein_slice (g : (o.lamp i).Bright) (p : Sheet M.N D)
    (k) (r : Receipts M (x.short p.box)) :
    (x.skein d o.toViewer w p.box).Cut
      (fun _ => o.slice (x.caster.sheet M * p) k r i)
      (o.slice (x.ctx.sheet * p) k (x.dress r) i) := by
  have h : x.ctx.sheet.tag = (x.caster.sheet M).tag := zero_add _
  simp only [Office.slice, Sheet.mul_tag, h]
  exact x.skein_claim d _ w g _ r

variable {t : Term I D} (c : Challenge M t)

open Fuse.Seam in
theorem skein_solution (g : (o.lamp i).Bright) (h l) :
    (x.skein d o.toViewer w (t.sheet M).box).Cut
      (fun _ => c.solution o (x.caster.sheet M) h l i)
      (c.solution o x.ctx.sheet (fun _ => x.dress (h _)) (fun _ => x.dress (l _)) i) := by
  simp only [Challenge.solution]
  let b j := x.skein d o.toViewer w (c.port j).box
  let e k := x.skein d o.toViewer w (c.dest k).box
  refine (arrow_lift e _ ?_).pull
    (((arrow_matrix b e ?_).push (cut_prodPi b ?_)).sup (cut_prodPi e ?_))
  · exact fun k => x.skein_map d _ w (c.aim k)
  · exact fun k j => x.skein_map d _ w (c.via j k)
  · exact fun j => x.skein_slice d o w g _ _ (h j)
  · exact fun k => x.skein_slice d o w g _ _ (l k)

end TestCase

open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I}

theorem Stamp.Normal.normalize {b : Stamp M} (n : b.Normal s)
    {f g : I → ℝ}
    (e : ∀ᶠ i in s.U.f, g i = f i * (M.bench i).rank (b.aux i)) :
    Tendsto (fun i => f i / s.unit b.mark i) s.U.f (𝓝 0) ↔
      Tendsto g s.U.f (𝓝 0) := by
  have nz : ∀ᶠ i in s.U.f, s.unit b.mark i * (M.bench i).rank (b.aux i) ≠ 0 :=
    n.factor.eventually (isOpen_ne.mem_nhds one_ne_zero)
  constructor
  · intro h
    refine (zero_mul (1:ℝ) ▸ h.mul n.factor).congr' ?_
    filter_upwards [nz,e] with i nz e
    have nu := left_ne_zero_of_mul nz
    rw [e]
    field_simp
  · intro h
    refine (zero_div (1:ℝ) ▸ h.div n.factor one_ne_zero).congr' ?_
    filter_upwards [nz,e] with i nz e
    have nu := left_ne_zero_of_mul nz
    have nr := right_ne_zero_of_mul nz
    rw [Pi.div_apply,e]
    field_simp

namespace TestCase

variable {D : Type} [AddCommGroup D] {x : TestCase M D}

/-- Charging solver at the caster. -/
theorem preview [Serre.Available.{0}] (n : x.stamp.Normal s)
    (fr : ∀ᶠ i in s.U.f, x.Fresh i)
    {t : Term I D} {o : Office M D} (full : ∀ᶠ i in s.U.f, (o.lamp i).Full)
    {c : Challenge M t}
    (start : o.Rules s (x.ctx.sheet * t.sheet M))
    (port : ∀ j, o.Rules s (x.ctx.sheet * c.port j))
    (dest : ∀ k, o.Rules s (x.ctx.sheet * c.dest k))
    (h : (o.screen s).solves c x.ctx.sheet) :
    c.Preview s o (x.caster.sheet M) x.stamp.mark := by
  intro r h' l vr vh vl
  have p := (Office.solves_iff start port dest
    ((x.dress_valid fr r).2 vr)
    (fun j => (x.dress_valid fr (h' j)).2 (vh j))
    (fun k => (x.dress_valid fr (l k)).2 (vl k))).mp h
  refine (n.normalize ?_).mpr p
  filter_upwards [fr,full] with i d g
  obtain ⟨w⟩ := g.runs
  exact x.skein_cost d _ w g (x.skein_slice d o w g.toGood.bright _ _ r)
    (x.skein_solution d o w c g.toGood.bright h' l)

end TestCase

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
