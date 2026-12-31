module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Glint.Railways

/-! # The duet -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace Glint
open XP Probe

open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {a : ℚ} {t : XP.Narrow (f.years I)}
local notation "X₀" => f.bare U F m c
local notation "X₁" => f.paid U F m c t a

variable {p : (f.years I).Buttons} {s : ℕ → ℕ}
variable {x v : Qty} {w : ℚ}


theorem sing (hv : F.White v)
    {d : Option F → ℕ} {r : Ruler ((f.years I).machine m) Idle (Line ℚ d)}
    {b : ℚ} {tag}
    (j : Spur.Pass X₀ r (base F v) none (park F x) x 0 v 0)
    (k : Spur.Pass X₁ ⟨r.reel,tag⟩ (Fee.shifted F b (colorless ∘ rays F v))
      none (park F x) x b v 0) :
    Nonempty (Duet f U F m c t a (d none) x b v) := by
  let e : Tandem f U F m c t a (d none) x b v :=
    ⟨j.track,k.track.ruler.tag,k.track.width,fun q =>
      (k.track.yaw q).trans (by erw [smul_zero,add_zero]),k.calib⟩
  suffices b = 0 → Nonempty (Prism e) from ⟨⟨e,fun h => (this h).some⟩⟩
  rintro rfl
  have pair : White F e.bare.s e.paid.s := ⟨rfl,fun _ => rfl⟩
  have p := white F v
  have eq (i : Line ℚ d) :
      (tag i).width = (r.tag i).width ∧ (tag i).yaw = 0 :=
    k.bear.inject (supports (O := X₁) (k.k.pencil.f.obj i))
      (supports (O := X₀) (j.k.pencil.f.obj i))
      ((k.k.label i.level).trans ((p.label i.level).trans
        (congrArg (only ℚ) (j.k.label i.level).symm)))
  exact ⟨{
    route := pair.route
    σ := Option F
    dim := d
    ruler := r
    tag := tag
    width i := (eq i).1
    zero i := (eq i).2
    s := _
    s' := _
    spine := p.route
    enters := enters F hv
    covers := covers F v
    cal := j.k
    cal' := k.k
    here q := ⟨(Spur.line d (park F x) none).obj (ln _ q),rfl,rfl⟩
  }⟩

variable [Service] [Forge.DialLaw] [Forge.WheelLaw] [GridLaw]

lemma railDuet (g : t.Backed U F a m p s) (hx : F.supports x) (hv : F.White v) (b : ℚ) :
    Nonempty (Duet f U F m c t a (F.light s) x b v) := by
  have h := g.choose_spec.age
  obtain ⟨z,r,r'⟩ := g.fuse (ok F h.nonempty hv s)
  exact sing hv (clear (c:=c) h hx hv r)
    (dark (c:=c) g b hx hv rfl (fun _ => rfl) r')

end Glint

lemma railLaw [XP.Service] [Forge.DialLaw] [Forge.WheelLaw] [GridLaw] : RailLaw where
  bare h _ := Glint.days h
  paid g _ := ⟨Glint.nights g, fun _ _ => Glint.railDuet g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
