/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Interpolation
public import OAI.NumberTheory.RankCircuits.Spectral.Fuel
public import OAI.NumberTheory.RankCircuits.Spectral.Reel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} {V : (C.views g).Obj}

variable {J : NSA.Obj.{0}}

/-- Scalar preserving both endpoints and commuting with trials. -/
structure Reel.Stable (P Q : V.Pt) (t : J → ℕˢ → V.Edge) (a : V.Edge) : Prop where
  left : P.Entry a P
  right : Q.Entry a Q
  comm : ∀ j k, a.comp (t j k) = (t j k).comp a

/-- Coefficient data. `k` indexes an offset in mesh units (think
subdiagonal of lower-triangular Toeplitz); `d` is the offset
for the variable `X`. `f`,`t`,`B` are target evaluation,
trial evaluations and derivative, respectively. -/
structure Reel.Pencil (τ : g.R) (P Q : V.Pt)
    (f : ℕˢ → V.Edge) (t : J → ℕˢ → V.Edge)
    (B : ℕˢ → V.Edge) (X : V.Edge) (d : ℕˢ) : Prop where
  target : Legal f
  trials : Legal t
  derivative : Legal B
  left : P.Entry X (P.shift (g.res d * τ))
  right : Q.Entry X (Q.shift (g.res d * τ))
  comm : ∀ j k, X.comp (t j k) = (t j k).comp X
  slope : ∀ i j, i ≠ j → ∃ a, Reel.Stable P Q t a ∧
    ∀ k, B k = a.comp (t i k - t j k)
  step : ∀ i, ∃ a, Reel.Stable P Q t a ∧
    ∀ k, f k = t i k + ((if d ≤ k then X.comp (B (k-d)) else 0) - a.comp (B k))

variable {n : ℕˢ} [G.Small (HFin n)] [g.Small (HFin n)]
  {τ : g.R} {P Q : V.Pt} {p q : (V.rack (HFin n)).Pt}
  {f B : ℕˢ → V.Edge} {t : J → ℕˢ → V.Edge}
  {a X : V.Edge} {d : ℕˢ}

private theorem stable_feed (hp : p.Reel τ P) (hq : q.Reel τ Q)
    (s : Reel.Stable P Q t a) (l : Legal t) (j : J) :
    let D := p.feed (V.toe n (t j)) q rfl
    D.Entry (V.hop n a 0) D :=
  feed_stable rfl (hp.hop_zero hp s.left) (hq.hop_zero hq s.right)
    (V.hop_comm n _ _ _ (s.comm j))

private theorem slope_id (i j : J)
    (s : ∀ k, B k = a.comp (t i k - t j k)) (lt : Legal t) (lb : Legal B) :
    V.toe n B = (V.hop n a 0).comp (V.toe n (t i) - V.toe n (t j)) := by
  apply V.tile_ext; intro r c
  rw [Hom.comp_sub, V.tile_sub, V.tile_toe B,
    V.tile_hop_toe (t i), V.tile_hop_toe (t j), add_zero, tsub_zero, s, Hom.comp_sub]
  split
  · rfl
  · simp

private theorem step_id (i : J)
    (s : ∀ k, f k = t i k + ((if d ≤ k then X.comp (B (k-d)) else 0) - a.comp (B k)))
    (lf : Legal f) (lt : Legal t) (lb : Legal B) :
    V.toe n f = V.toe n (t i) + (V.hop n X d - V.hop n a 0).comp (V.toe n B) := by
  apply V.tile_ext; intro r c
  rw [V.tile_add, Hom.sub_comp, V.tile_sub, V.tile_toe f, V.tile_toe (t i),
    V.tile_hop_toe B, V.tile_hop_toe B, add_zero, tsub_zero]
  by_cases h : hval r ≤ hval c
  · have e : hval r + d ≤ hval c ↔ d ≤ hval c - hval r := by
      standardize with h; omega
    simp only [ite_eq_left h, e]
    exact s _
  have e : ¬ hval r + d ≤ hval c := by standardize with h; omega
  simp [h,e]

variable [g.Small J] [Nonempty J] [(C.views g).BoxCompact]

theorem Reel.Pencil.interpolates
    (h : Reel.Pencil τ P Q f t B X d)
    (hp : p.Reel τ P) (hq : q.Reel τ Q) :
    Interpolates p q rfl (V.toe n f) (fun j => V.toe n (t j)) (V.toe n B) 0 := by
  have lt : Legal t := h.trials
  constructor
  · legal
  · intro i j ne
    obtain ⟨a,s,e⟩ := h.slope i j ne
    exact ⟨_, slope_id i j e lt h.derivative, stable_feed hp hq s lt j⟩
  intro i
  obtain ⟨a,s,e⟩ := h.step i
  refine ⟨_, step_id i e h.target lt h.derivative, ?_⟩
  intro k l D
  apply le_of_eq
  have lw : Legal (fun j => p.feed (V.toe n (t (k j))) q rfl) := by legal
  change D.Entry _ D
  apply Entry.of_isGLB rfl (core_spec lw)
  rintro _ ⟨j,rfl⟩
  exact ((feed_stable rfl (hp.hop hp h.left) (hq.hop hq h.right)
    (V.hop_comm n _ _ _ (h.comm (k j)))).sub
      (stable_feed hp hq s lt (k j))).left (core_le lw j)

open IPred

/-- Evaluate a scratch pencil tree. -/
theorem reel_ignite {I T : NSA.Obj.{0}} [g.Small I]
    [Testable (IPred I)] [Testable T] [Nonempty (HFin n)]
    (pos : 1 < g.res (hcard J)) (size : g.res (hcard I) < g.res (hcard J) - 1)
    (nn : 0 ≤ τ)
    (F : IPred I → T → ℕˢ → V.Edge)
    (base : ∀ u k, P.Entry (F emptyP u k) (Q.shift (g.res k * τ)))
    (step : ∀ s i, i ∉ s → ∀ u,
      ∃ (r : J → T), ∃ B X d, Reel.Pencil τ P Q (F (plus i s) u)
        (fun j => F s (r j)) B X d)
    (u : T) (l : Legal F := by legal) :
    ∀ k < n, P.Entry (F fullP u k) (Q.shift (g.res k * τ)) := by
  obtain ⟨p,hp⟩ := reel (n:=n) P nn
  obtain ⟨q,hq⟩ := reel (n:=n) Q nn
  apply (hp.toe hq).mp
  apply Entry.of_le
  refine fuel_zero (fun s v => p.leak (V.toe n (F s v)) q) _ pos size
    (fun v => ((hp.toe hq).mpr (fun k _ => base v k)).leak.le) ?_ u
  intro s i h b hbound v
  obtain ⟨r,B',X',d',pencil⟩ := step s i h v
  simpa only [sub_zero] using (pencil.interpolates hp hq).uniform (fun j => hbound (r j))

end OAI.NumberTheory.RankCircuits.Arena.Pt
