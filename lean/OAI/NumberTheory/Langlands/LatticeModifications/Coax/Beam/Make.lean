module
public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Beam.CheapPack
public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Beam.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Spur.BeamSpur
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Glint.Railways

/-! # Making cheap tracks -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax.Beam

open Pair.Illum
open Emission Supply PIT
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

open Touchdown

section

variable {I σ : Type}

lemma cheap [Finite σ] {M : Machine I} {D ι : Type} [AddCommGroup D] {p : σ → Forge M}
    [Forge.WheelLaw] [GridLaw]
    {e : Edict M D ι} {z : Forge.Wheel p} {θ}
    {d : Deck e.st.U} (basic : e.Basic) (ok : z.Ok e θ)
    (cost : Last d z.atlas.whole) : Cheap d z.reel :=
  fun x => Budget.mono cost (((Forge.WheelLaw.licit basic ok).ready basic).footprint x.level)

lemma Lower.slice {K : Ac.{0}} [Tensor K] {T : Theme I}
    {P : Bonus.Port K T} {dim : σ → ℕ} {r : Rule P dim}
    {p s d} (l : Lower P p s d r) (x) (i) :
    Lower P p s d (Spur.slice dim x i r) where
  cheap _ := l.cheap _
  bound := Bound.cut (Spur.line dim x i) inferInstance (Spur.keeps _ _ _) l.bound
  free := Cabled.cut (Spur.line dim x i) inferInstance (Spur.keeps _ _ _) l.free

lemma Lower.day [Forge.WheelLaw] [GridLaw]
    {K : Ac.{0}} [Tensor K] {T : Theme I} {P : Bonus.Port K T}
    {p s d} (h : P.x.Age P.U p s d P.F P.m)
    [Finite σ] {L : Daylot σ}
    (ok : L.Ok P.F s) (cv : (L.stencil P.F).Covers P.F.cone)
    (en : (L.stencil P.F).route.Enters (Lab.orthant σ) P.F.cone)
    {z : P.x.Floatwheel p P.m L} (r : z.Ready P.U P.F) (cost : Last d z.atlas.whole) :
    Lower P p s d z.ruler := by
  have hc := Beam.cheap h.basic r cost
  exact ⟨hc, Bound.day ok cv en r cost, Cabled.day ok cv en r⟩

open Glint

lemma lower [Forge.WheelLaw] [GridLaw]
    {K : Ac.{0}} [Tensor K] {T : Theme I} (P : Bonus.Port K T)
    {p s d v} (h : P.x.Age P.U p s d P.F P.m) (hv : P.F.White v)
    {z : P.x.Floatwheel p P.m (lot P.F s v)}
    (r : z.Ready P.U P.F) (cost : Last d z.atlas.whole) :
    Lower P p s d z.ruler :=
  Lower.day h (ok P.F h.nonempty hv s) (covers P.F v) (enters P.F hv) r cost

end

open XP Probe
open DG

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {a : ℚ} {t : XP.Narrow (f.years I)}
local notation "X₀" => f.bare U F m c
local notation "X₁" => f.paid U F m c t a

variable {p : (f.years I).Buttons} {s : ℕ → ℕ} {d : Deck U}
variable {x v : Qty} {w : ℚ}

open Glint

-- Adapted from Pair.Illum.RailProof.
theorem sing (hv : F.White v)
    {dim : Option F → ℕ} {r : Ruler ((f.years I).machine m) Idle (Line ℚ dim)}
    {b : ℚ} {tag}
    (j : Spur.Pass X₀ r (base F v) none (park F x) x 0 v 0)
    (k : Spur.Pass X₁ ⟨r.reel, tag⟩ (Fee.shifted F b (colorless ∘ rays F v))
      none (park F x) x b v 0)
    (lr : Lower (port f U F m) p s d r) :
    ∃ g : Duet f U F m c t a (dim none) x b v, Both p s d g := by
  let e : Tandem f U F m c t a (dim none) x b v :=
    ⟨j.track, k.track.ruler.tag, k.track.width, fun q =>
      (k.track.yaw q).trans (by erw [smul_zero, add_zero]), k.calib⟩
  suffices H : b = 0 → ∃ w : Prism e, Lower (port f U F m) p s d w.ruler by
    choose w lw using H
    exact ⟨⟨e, w⟩, lr.slice _ _, lw⟩
  rintro rfl
  have pair : White F e.bare.s e.paid.s := ⟨rfl, fun _ => rfl⟩
  have wh := white F v
  have eq (i : Line ℚ dim) :
      (tag i).width = (r.tag i).width ∧ (tag i).yaw = 0 :=
    k.bear.inject (supports (O := X₁) (k.k.pencil.f.obj i))
      (supports (O := X₀) (j.k.pencil.f.obj i))
      ((k.k.label i.level).trans ((wh.label i.level).trans
        (congrArg (only ℚ) (j.k.label i.level).symm)))
  exact ⟨{
    route := pair.route
    σ := Option F
    dim := dim
    ruler := r
    tag := tag
    width i := (eq i).1
    zero i := (eq i).2
    s := _
    s' := _
    spine := wh.route
    enters := enters F hv
    covers := covers F v
    cal := j.k
    cal' := k.k
    here q := ⟨(Spur.line dim (park F x) none).obj (ln _ q), rfl, rfl⟩
  }, lr⟩

variable [Forge.WheelLaw] [GridLaw] [Forge.DialLaw]

lemma day (h : (f.years I).Age U p s d F m) (hx : F.supports x) (hv : F.White v) :
    ∃ z : Track X₀ (F.light s) x 0 v 0, Lower (port f U F m) p s d z.ruler := by
  let := Encodable.ofCountable (Option F)
  have k := ok F h.nonempty hv s
  have r := h.drum_ready k
  exact ⟨(clear (c := c) h hx hv r).track, (lower (port f U F m) h hv r (drum_budget h k)).slice _ _⟩

variable [Service]

lemma duet (u : t.Funds U F a m p s d) (hx : F.supports x) (hv : F.White v) (b : ℚ) :
    ∃ z : Duet f U F m c t a (F.light s) x b v, Both p s d z := by
  obtain ⟨z, r, r', cost⟩ := economical_fuse u (ok F u.age.nonempty hv s)
  have g : t.Backed U F a m p s := ⟨_, u⟩
  exact sing hv (clear (c := c) u.age hx hv r)
    (dark (c := c) g b hx hv rfl (fun _ => rfl) r') (lower (port f U F m) u.age hv r cost)

-- Adapted from Glint.nights.
lemma night (u : t.Funds U F a m p s d) (hx : F.supports x) (hv : Live F a v w) (b : ℚ) :
    ∃ z : Track X₁ (F.light s) x b v w, Cheap d z.ruler.reel := by
  let l := duo (colorless ∘ F.rays) ⟨v, w⟩
  have live (i) : (l i).Live F a := by
    cases i with
    | none => exact hv
    | some i => exact colorless_live (Torches.white_unary (F.sun_rays i) u.lit.unary) u.lit.pos
  obtain ⟨_, r, cost⟩ := economical u live
  have g : t.Backed U F a m p s := ⟨_, u⟩
  have hc := cheap u.basic r cost
  exact ⟨(dark (c := c) g b hx (live none).white rfl (fun _ => rfl) r).track,
    fun _ => hc _⟩

omit [Serre.Available] in
theorem assembled : Result where
  wheel := economical
  track h hx hv _ := day h hx hv
  paid h hx hv b _ := night h hx hv b
  duet h hx hv b _ := duet h hx hv b

end OAI.NumberTheory.Langlands.LatticeModifications.Coax.Beam
