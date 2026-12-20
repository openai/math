module
public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth

/-- A pseudometric valued in the hyperreals. -/
structure CloudFog {X : Type*} (d : X → X → ℝˢ) : Prop where
  self (x) : d x x = 0
  sym (x y) : d x y = d y x
  tri (x y z) : d x z ≤ d x y + d y z

namespace CloudFog
variable {X : Type*} {d : X → X → ℝˢ} (h : CloudFog d)

include h

lemma nonneg (x y) : 0 ≤ d x y := by
  trop only [h.tri x y x, h.self x, h.sym y x]

lemma trans {x y z} (hxy : d x y ≺ 1) (hyz : d y z ≺ 1) : d x z ≺ 1 := by
  trop only [hxy, hyz, h.nonneg x z, h.tri x y z]

lemma finite {x y o} (hx : d x o ≼ 1) (hy : d y o ≼ 1) : d x y ≼ 1 := by
  trop only [hx, hy, h.sym o y, h.nonneg x y, h.tri x o y]

omit h in
def chrono (h : CloudFog d) (o : X) : Setoid {x // d x o ≼ 1} where
  r x y := d x y ≺ 1
  iseqv := ⟨fun x => by rw [h.self]; trop,
    fun w => h.sym .. ▸ w, fun a b => h.trans a b⟩

def Cloud (o : X) := Quotient (chrono h o)

variable {o : X}

def drop (x) (hx : d x o ≼ 1) : Cloud h o :=
  Quotient.mk _ ⟨x,hx⟩

lemma drop_eq {x y : X} (hx : d x o ≼ 1) (hy : d y o ≼ 1) :
    h.drop x hx = h.drop y hy ↔ d x y ≺ 1 :=
  Quotient.eq

lemma self_finite (x : X) : d x x ≼ 1 := by rw [h.self]; trop

@[elab_as_elim, cases_eliminator]
lemma induction {P : Cloud h o → Prop} (u : Cloud h o)
    (drop : ∀ x hx, P (h.drop x hx)) : P u :=
  Quotient.inductionOn u fun z => drop z.1 z.2

def sep : Cloud h o → Cloud h o → ℝ :=
  Quotient.lift₂ (fun x y => sts (d x y)) (by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨u,hu⟩ ⟨v,hv⟩ (hx' : d x u ≺ 1) (hy' : d y v ≺ 1)
    change sts (d x y) = sts (d u v)
    shadow_part ℝˢ [h.finite hx hy, h.finite hu hv]
    trop only [hx',hy', h.sym u x, h.sym v y, h.tri x u y, h.tri u v y, h.tri u x v, h.tri x y v])

instance : MetricSpace (Cloud h o) where
  dist := h.sep
  dist_self := by
    intro u
    cases u with | drop x hx =>
      change sts (d x x) = 0
      shadow_part ℝˢ [h.self_finite x]
      rw [h.self]; trop
  dist_comm := by
    intro u v
    cases u with | drop x hx =>
    cases v with | drop y hy =>
    exact congrArg sts (h.sym x y)
  dist_triangle := by
    intro u v w
    cases u with | drop x hx =>
    cases v with | drop y hy =>
    cases w with | drop z hz =>
    change sts (d x z) ≤ sts (d x y) + sts (d y z)
    shadow_part ℝˢ [h.finite hx hz, h.finite hx hy, h.finite hy hz]
    trop only [h.tri x y z]
  eq_of_dist_eq_zero := by
    intro u v
    cases u with | drop x hx =>
    cases v with | drop y hy =>
    intro (k : sts (d x y) = 0)
    shadow_part ℝˢ [h.finite hx hy] at k
    exact (h.drop_eq _ _).mpr (by trop)

lemma has_dist {x y} (hx : d x o ≼ 1) (hy : d y o ≼ 1) :
    HasSt (d x y) (dist (h.drop x hx) (h.drop y hy)) :=
  has_sts (h.finite hx hy)

variable (f : X → X) (hf : ∀ x y, d (f x) (f y) = d x y) (hf0 : d (f o) o ≼ 1)
include hf hf0

lemma via_finite (x) (hx : d x o ≼ 1) : d (f x) o ≼ 1 := by
  trop only [hx,hf0,h.nonneg (f x) o,h.tri (f x) (f o) o,hf x o]

/-- Descend an isometry. -/
def via : Cloud h o → Cloud h o :=
  Quotient.lift (fun x => h.drop (f x) (h.via_finite f hf hf0 _ x.2)) (by
    intro x y hr
    apply (h.drop_eq _ _).mpr
    simpa only [hf] using (show d x y ≺ 1 from hr))

lemma via_drop (x) (hx : d x o ≼ 1) :
    h.via f hf hf0 (h.drop x hx) = h.drop (f x) (h.via_finite f hf hf0 x hx) :=
  rfl

lemma isometry_via : Isometry (h.via f hf hf0) := by
  apply Isometry.of_dist_eq
  intro u v
  cases u with | drop x hx =>
  cases v with | drop y hy =>
  rw [via_drop,via_drop]
  exact congrArg sts (hf x y)

end CloudFog
end OAI.NumberTheory.RankCircuits.Pas
