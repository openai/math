module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Furnace
public import OAI.NumberTheory.Langlands.EN.Socket.Pole
public import OAI.NumberTheory.Langlands.BTSmoothing

/-!
# Boiler criterion

Input for heat estimate for period transfer. Derives active Boil estimates
from a macro HC horizontal realization on plain readings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay

open EN
open scoped Ac

variable {r : Run} {b : Bay r} {u : ℕ → PosReal}
  {K : LabelKit} {G : Geo K} [Env] [Control G] [Split G] {A : ALab K}

/-- Plain horizontal realization with thermal stripe properties.
Chart fields mirror `BiproData`.
The vertical and read fields come from `Head` via composition with the
copy isometry; the last two fields are from Story.Sound. -/
structure Volume.Boiler (v : b.Volume u) (S : Socket G) (wire : S.plan.Wire A) where
  axis : S.W.HC
  incl (i : r.C.I) : Mor axis (S.box wire)
  proj (i : r.C.I) : Mor (S.box wire) axis
  total : ∑ i, (proj i ≫ₐ incl i) = aid _
  scalar : v.R →+* Mor axis axis
  watch : Matrix r.C.I r.C.I v.R →+* Mor (S.box wire) (S.box wire)
  entry (p i j) : incl i ≫ₐ watch p ≫ₐ proj j = scalar (p j i)
  nil {z} : Run.Stripe.Nil r (r.fuel b.W₁ u) z →
    (S.W.eval 1).map (scalar (v.binder.stripe z)) = 0
  teich {z c} : 0 ≤ c → Run.Stripe.Teich r (r.fuel b.W₁ u) c z → ∀ h,
    ((S.W.eval h).map (scalar (v.binder.stripe z))).range = S.W.drop h h c ⊤
  Y : BTProb
  screen : Screen G A.lab Y
  guard : screen.Guard A
  sm : SmoothingAPI.{0}
  copy (L) : Score2 (BTWin (0 : Y) L) → b.Flags ⟨u,L⟩
  zero (L) : copy L 0 = 0
  isometry (L) : Isometry (copy L)
  vertical (L) : copy L (smth 0 L 0) = dilate L (b.sky ⟨u,L⟩)
  read (L θ p) : Plain v.binder.ink.post.proj p → IsIdempotentElem p →
    copy L (rayFlag 0 L (((S.poles wire).map screen.view).pt .pos (watch p))) =
      (v.book L θ).pos p
  norm (L θ) : (v.book L θ).Normalized
  level (L θ) {p} : IsIdempotentElem p →
    pairing (b.sky ⟨u,L⟩) ((v.book L θ).pos p) = 0 ∧
    pairing (b.sky ⟨u,L⟩) ((v.book L θ).neg p) = 0

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open EN

structure BoilerAPI : Prop where
  firing {r : Run} {b : Bay r} {u : ℕ → PosReal}
    {K : LabelKit} {G : Geo K} [Env] [Control G] [Split G] {A : ALab K}
    {v : b.Volume u} {S : Socket G} {wire : S.plan.Wire A} :
    v.Boiler S wire → v.Firing

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
