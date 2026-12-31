module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Tools
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Register
public import OAI.NumberTheory.Langlands.Bose.Energy

/-!
# Polygon heaters

Heat every register basis index by the placements of a transverse polygon
on both ends. Gives a point in the realized system on every row.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose

variable {K : Type} [Field K] {T : Thermal K}

def Thermal.polygon (T : Thermal K) (A : Row Wires) (P : Body) : T.Raw A :=
  .pair fun i _ =>
    (labels P.base id).shift (-(P.width * logCard (A.Raw i.n) / 2))

def Model.poly (M : Model T) (A : Row Wires) (P : Body) : M.sys A :=
  M.pt (T.polygon A P)

structure PolygonRawLaw (T : Thermal K) : Prop where
  zero (A) : T.polygon A 0 = 0
  good (A P) : (T.polygon A P).Good
  prices (A P Q) {J : ℝ} (hJ : 0 < J) :
    T.Prices (T.polygon A P) (T.polygon A Q) J (A.rate * P.energy Q / (2 * J))

structure PolygonLaw (M : Model T) : Prop where
  act {A B} (e : A.Iso B) (P) :
    M.sys.act e (M.poly A P) = M.poly B P
  sum {A B} (h : A.Same B) (P) :
    M.poly h.sum P = M.sys.sum h (M.poly A P) (M.poly B P)
  mul (A B P) :
    M.poly (A * B) P = M.sys.mul (M.poly A P) (M.poly B P)
  triangular {a b : Lab kit} (e : Lab.Gate (a.prod b) (a.prod b))
      (he : ∀ x y, (e (x,y)).1 = x) (P : Body) :
    let z := M.sys.act (joinIso a b) (M.sys.mul (M.poly (register a) P) 0)
    M.sys.act (gate e) z = z

/-- API assumption. -/
class PolygonAPI : Prop where
  polygonLaw : ∀ {K} [Field K] (T : Thermal K), PolygonRawLaw T
  polyLaw : ∀ {K} [Field K] {T : Thermal K} (M : Model T), PolygonLaw M

alias Thermal.polygonLaw := PolygonAPI.polygonLaw
alias Model.polyLaw := PolygonAPI.polyLaw

namespace Model

variable [PolygonAPI] (M : Model T) (A : Row Wires)

@[simp] lemma poly_zero : M.poly A 0 = 0 := by
  rw [poly, T.polygonLaw.zero, pt_zero]

variable [ThreadAPI]

lemma dist_sq_poly (P Q : Body) :
    dist (M.poly A P) (M.poly A Q) ^ 2 = A.rate * P.energy Q :=
  (M.energy (T.polygonLaw.good ..) (T.polygonLaw.good ..)
    (fun _ h => T.polygonLaw.prices A P Q h)).2

@[simp] lemma rk_poly (P : Body) : rk (M.poly A P) = 0 := by
  simpa [poly, T.polygonLaw.zero] using
    (M.energy (T.polygonLaw.good ..) (T.polygonLaw.good ..)
      (fun _ h => T.polygonLaw.prices A P 0 h)).1

lemma centered_poly (P : Body) : M.sys.Centered (M.poly A P) :=
  M.energy_centered (T.polygonLaw.good ..) (fun _ h => by
    simpa [T.polygonLaw.zero] using T.polygonLaw.prices A P 0 h)

end Model
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
