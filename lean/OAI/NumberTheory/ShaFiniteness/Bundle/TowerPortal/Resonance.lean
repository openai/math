module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Join
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Swing

/-! Compatibility of windows. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal

/-- Commuting square transfer (vertical maps `f, g`). -/
theorem Link.square [D.Strict] {X Y Z U : ObFam C} {x y z u : D.Obj}
    (l : P.Link X x) (m : P.Link Y y) (r : P.Link Z z) (n : P.Link U u)
    {p : X.Arrow Y} {q : Z.Arrow U} {f : X.Arrow Z} {g : Y.Arrow U}
    (h : ∀ᶠ i in s.filter, (q i).comp (f i) = (g i).comp (p i)) :
    (r.map n q).comp (l.map r f) = (m.map n g).comp (l.map m p) := by
  rw [← l.map_comp, ← l.map_comp]
  exact l.map_congr' _ h

namespace Swing

/-- As in `Link.square`, but allowing horizontal maps semilinear. -/
theorem square [D.Strict] {X Y Z U : ObFam C} {x y z u : D.Obj}
    (S : P.Swing M N)
    (l : P.Link X x) (m : P.Link Y y) (r : P.Link Z z) (n : P.Link U u)
    (t : ℝ) (p : ∀ i, X i → Y i) (q : ∀ i, Z i → U i)
    (hp : ∀ i, (M i).Semi t _ _ (p i)) (hq : ∀ i, (M i).Semi t _ _ (q i))
    {f : X.Arrow Z} {g : Y.Arrow U}
    (h : ∀ᶠ i in s.filter, ∀ a, q i (f i a) = g i (p i a))

    (a) :
    S.mapSemi r n t q hq (l.map r f a) = m.map n g (S.mapSemi l m t p hp a) := by
  suffices e : (S.mapSemi r n t q hq).comp (l.map r f).toAdd =
      (m.map n g).toAdd.comp (S.mapSemi l m t p hp) from DFunLike.congr_fun e a
  rw [← S.mapSemi_pre, ← S.mapSemi_post]
  exact S.mapSemi_congr' _ _ rfl (h.mono fun _ hi => funext hi)

variable [D.Strict] {X : TowerFam M} {x : Tower N}
variable {L K A B : X.Lats} {L' K' A' B' : x.Lat}

theorem resonant_zero_iff
    {l : P.Link (L.window K) (L'.window K')} {m : P.Link (A.window B) (A'.window B')}
    (h : ∀ᶠ i in s.filter, L i ≤ A i) (k : ∀ᶠ i in s.filter, K i ≤ B i)
    (h' : L' ≤ A') (k' : K' ≤ B') :
    S.Resonant l m 0 ↔ l.map m (L.peek K A B) = L'.peek K' A' B' := by
  have e : S.mapSemi l m 0 (fun _ => Lat.peekShift 0 _ _ _ _)
      (fun _ => Lat.semi_peekShift ..) = (l.map m (L.peek K A B)).toAdd := by
    rw [← S.mapSemi_zero]
    exact S.mapSemi_congr' _ _ rfl ((h.and k).mono fun _ a => funext (Lat.peekShift_zero a.1 a.2))
  simp_rw [Resonant, e, Obj.Hom.toAdd_apply, Lat.peekShift_zero h' k']
  exact ⟨Obj.Hom.ext, by intro h; rw [h]; exact fun _ => rfl⟩

theorem TLink.window_peek {l : S.TLink X x}
    (h : l.Join L L') (k : l.Join K K') (ha : l.Join A A') (hb : l.Join B B')
    (p : ∀ᶠ i in s.filter, L i ≤ A i) (q : ∀ᶠ i in s.filter, K i ≤ B i) :
    (l.window h k).map (l.window ha hb) (L.peek K A B) = L'.peek K' A' B' :=
  (resonant_zero_iff p q (h.le ha p) (k.le hb q)).mp
    (l.resonant h k ha hb 0 (by simpa) (by simpa))

theorem TLink.window_trim {l : S.TLink X x}
    (h : l.Join L L') (k : l.Join K K') (ha : l.Join A A') (hb : l.Join B B')
    (p : ∀ i, L i ≤ A i) (q : ∀ i, K i ≤ B i) :
    (l.window h k).map (l.window ha hb) (fun i => Lat.trim (p i) (q i)) =
      Lat.trim (h.le ha (.of_forall p)) (k.le hb (.of_forall q)) := by
  have e : (fun i => Lat.trim (p i) (q i)) = L.peek K A B :=
    funext fun i => (Lat.peek_eq (p i) (q i)).symm
  rw [e, TLink.window_peek h k ha hb (.of_forall p) (.of_forall q)]
  exact Lat.peek_eq _ _

end Swing
end StagePortal
end OAI.NumberTheory.ShaFiniteness
