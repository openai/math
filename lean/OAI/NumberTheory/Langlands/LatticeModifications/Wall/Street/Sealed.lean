module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Dock.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Door
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared.RimTwins
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil

/-!
# Special atlas: the marker predicts the boundary score
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Mosaic Polygon Profile
variable {A B : R.Alg} {d : Dock R.p A} {i : R.I} {k : ℕ}
    {a : Mosaic (S.profile i).word}

abbrev stdpart (i : R.I) (x : S.atlas ⊤ A) :=
  VertexData.map (R.unjet _) (x i)

abbrev ClearStd (a : Mosaic (S.profile i).word) (x : S.atlas ⊤ A) :=
  Cleared a (R.p : WittVector R.p A) (stdpart i x)

namespace Cleared

abbrev draft {x : S.atlas ⊤ A} (h : ClearStd a x) (k : ℕ) : Door R k A :=
  Gauge.trunc k h.tally

lemma move_draft {x : S.atlas ⊤ A} {y : S.atlas ⊤ B}
    (h : ClearStd a x) (h' : ClearStd a y) (k : ℕ)
    (f : A ⟶ B) (hx : (S.atlas ⊤).map f x = y) :
    (Door R k).map f (h.draft k) = h'.draft k := by
  subst y
  have ex : VertexData.map (WittVector.map f.hom.toRingHom) (stdpart i x) =
      stdpart i ((S.atlas ⊤).map f x) := by
    have : (WittVector.map f.hom.toRingHom).comp (R.unjet A) = (R.unjet B).comp (R.jetMap ⊤ f) :=
      RingHom.ext (R.map_unjet f)
    unfold stdpart
    rw [← vertex_comp, this]
    rfl
  rw [draft, draft]
  rw [← h.move_tally _ h' (map_natCast ..) ex, Gauge.trunc_map]
  rfl

lemma same_draft [PerfectRing A R.p] {x y : S.atlas ⊤ A}
    (h : ClearStd a x) (h' : ClearStd a y)
    {l : ℕ∞} (hk : 0 < k) (hl : ((k+k : ℕ) : ℕ∞) ≤ l)
    (he : (S.forget (le_top : l ≤ _)).app x = (S.forget le_top).app y) :
    h.draft k = h'.draft k := by
  let t := cut R.p k (WittVector R.p A)
  let f := JetRing.of (p := R.p) (l := (k : ℕ∞)) (R := A)
  have e := h.near_tally h' R.p k (dvd_pow_self _ hk.ne') (Dock.part_precision (d := .all _ _) hl he)
  have hf : f ((R.p : WittVector R.p A)^k) = 0 := by rw [map_pow, map_natCast]; exact JetRing.pow_eq_zero _
  let g := t.lift f hf
  have eq : f = g.comp t.pay := RingHom.ext fun _ => (t.lift_pay _ hf _).symm
  change Gauge.map f h.tally = Gauge.map f h'.tally
  rw [eq, Gauge.map_comp_apply, e]
  rfl

end Cleared

abbrev flashes (R : Roster) (k : ℕ) (A : R.Alg) : Door R k A →* Door R k A :=
  Gauge.shiftMap R.σ (JetRing.map (pfrob A R.p))

lemma flashes_map (f : A ⟶ B) (x : Door R k A) :
    flashes R k B ((Door ..).map f x) = (Door ..).map f (flashes R k A x) := by
  have h : (JetRing.map (p := R.p) (l := k) (pfrob B R.p)).comp (JetRing.map f.hom.toRingHom) =
      (JetRing.map f.hom.toRingHom).comp (JetRing.map (pfrob A R.p)) := by
    rw [← JetRing.map_comp, ← JetRing.map_comp]
    exact congrArg _ (RingHom.ext fun _ => (map_pow f.hom _ _).symm)
  exact funext fun _ => Units.ext (Matrix.ext fun _ _ => RingHom.congr_fun h _)

open _root_.OAI.NumberTheory.Langlands.Witt in
lemma mark_draft [PerfectRing A R.p] (x : S.atlas ⊤ A) (h : ClearStd a x)
    (g : Gauge R.n R.E (WittVector R.p A)) (hg : S.Mark x i (Gauge.laurent g)) (k : ℕ) :
    flashes R k A (Gauge.trunc k g) * h.draft k = Gauge.trunc k g := by
  have e : Gauge.laurent h.tally = S.trip x i :=
    h.trip Laurent.of (Laurent.pu ..) (by rw [map_natCast]; rfl)
  let w := Gauge.shiftMap R.σ (WittVector.map (pfrob A R.p)) g
  have ew : R.ratF A (Gauge.laurent g) = Gauge.laurent w :=
    funext fun _ => Units.ext (Matrix.ext fun _ _ => Laurent.map_of ..)
  unfold Shape.Mark at hg
  rw [← e, ew, ← map_mul] at hg
  have ew' : flashes R k A (Gauge.trunc k g) = Gauge.trunc k w :=
    funext fun _ => Units.ext (Matrix.ext fun _ _ => JetRing.map_of ..)
  rw [ew']
  exact (map_mul (Gauge.trunc k) w h.tally).symm.trans
    (congrArg _ (Gauge.laurent_injective hg).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
