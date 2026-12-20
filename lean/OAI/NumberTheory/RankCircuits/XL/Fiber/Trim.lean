module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Bar

/-!
# The factor Q; thinness off the knots

For a bar cutting out panels only of the standard line,
f is a Qth power modulo the bar at any clear point.

In particular at slim points, the bar z gives this factor Q in
the length computation. But we also have an upper bound Q there,
from the possible spin elements in the point stabilizer; this yields
thinness. No minimal-constant hypothesis needed here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

namespace Page.Point

variable [FiberAPI] {A : Page q} {x : A.Point}

/-- There is always a needle through a point. -/
lemma pin (x : A.Point) : ∃ t f, Needle q t f ∧ f ∈ x.m := by
  obtain ⟨_,p,h⟩ := x.chart
  obtain ⟨_,k,b,m⟩ := x.residue h
  exact ⟨_,_,⟨p,_,k,b,rfl⟩,m⟩

variable {t f : X}

lemma Bar.yin {b P} (h : x.Bar b P) (p : Needle q t f) (mf : f ∈ x.m)
    (mb : b ∈ x.m) (n : A.n ≠ 0) (c : x.Clear)
    (std : ∀ g, x.On (whirl g) → P g → line A.n g.1 = line A.n 1) :
    A.yin f ∈ x.m ∧ f ∈ x.R * (⌜b⌝ + ⌜(A.yin f) ^ (q.val ^ A.n)⌝) := by
  have z := h.cuts
    (show f - (A.yin f) ^ (q.val ^ A.n) ∈ x.R by silk [p.yin_mem A c,x.ring])
    (fun g i k => p.yin_power A ((isUnit_residue q _ n _).mp
      (a_unit (line_eq_one.mp (std g i k)))))
  silk [x.ring,p.yin_mem A c,inv_pow (A.yin f) (q.val ^ A.n)]

namespace Slim

variable (h : x.Slim)
include h

lemma upper {a} (ha : a ∈ x.posts) :
    Kq.res q A.n (wind a q) = GL2.upper (Auto.residue q A.n (wind a q).b) := by
  -- Difference column always vanishes at our point.
  have van (T) : act (wind a q) T - T ∈ line A.n 1 := by
    apply h.straight
    have e := x.echo ha (h.clear.peg T)
    rw [A.peg_deck (stop_le ha)] at e
    silk [x.ring,h.clear.peg_sub (act (wind a q) T) T]
  apply res_is_upper (Deck.wind_det (stop_le ha) q)
  · simpa [line_one,e₁,act] using van e₁
  · simpa [line_one,e₂,act] using van e₂

lemma cap : x.Cap (q.val ^ A.n) :=
  x.cap (ZMod.card _).le (fun a z => Kq.res q A.n (wind a q) = GL2.upper z)
    (fun _ g => ⟨_,h.upper g⟩)
    (fun _ g _ j _ e d => A.wind_res (h.clear.posts_le g) (h.clear.posts_le j)
      (e.trans d.symm))

lemma thin (p : A.n ≠ 0) : x.Thin := by
  obtain ⟨_,_,n,m⟩ := x.pin
  obtain ⟨a,b⟩ := x.z_bar.yin n m x.z p h.clear fun _ i _ => h.on i
  exact x.thin_of_power h.cap n m (n.yin_shine A) a b

end Slim

/-- Thin off the knots. -/
lemma trim (k : ¬ x.Knot) : x.Thin := by
  by_cases c : x.Clear
  · by_cases z : A.n = 0
    · exact x.tame_thin z
    obtain ⟨g,y,s,i⟩ := x.rotate
    have d := helm_mem g
    have cy := (Clear.motion s (helm_harbor _) (A.staysF _ d)).mpr c
    have n (h : y.Knot) : False := k (by rw [h.fixed s]; exact h)
    exact ((cy.slim z n i).thin z).move d s
  exact cusp_thin c

end Page.Point
end OAI.NumberTheory.RankCircuits.XL.Fiber
