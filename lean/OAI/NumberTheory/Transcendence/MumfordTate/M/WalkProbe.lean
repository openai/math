module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Walk
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeAlong

/-!
# Computing walks by probes

Along a probe on base-changed geometry (e.g. a chart),
restriction of one class at different points is related
by transport. Also, representatives exist along paths and
on neighborhoods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage

open AlgebraicGeometry CategoryTheory Betti Curves
open scoped unitInterval

variable (S : Stage)
variable (R : Type) [Ring R]
variable {k l : Type} [CommRing k] [CommRing l] [Algebra ℚ k] [Algebra ℚ l]
  {s : k →+* ℂ} {x : k} {z : S.base.plane}
  {t : l →+* ℂ} {y : l} {w : S.base.plane}
variable {A : Scheme.{0}} {X : Cell (SFT A)} {r : A ⟶ S.C.S} (u : Cell.Along X S.atLine r)
  {P : Type} [TopologicalSpace P]

/-- How the fiber over a point is computed in a base change. -/
structure Enters {A : Scheme.{0}} {X : Cell (SFT A)} {r : A ⟶ S.C.S}
    (u : Cell.Along X S.atLine r)
    (s : k →+* ℂ) (x : k) (a : A.pt ℂ) where
  f : Sp k ⟶ A
  along : Cell.Along (S.atPt x) X f
  place : f ≫ r = S.place x
  comp : along.comp' u _ place = S.ptLine x
  pt : f.pt (Sp.pt s) = a

namespace Enters

variable {S u} {a : A.pt ℂ}

abbrev pull (e : S.Enters u s x a) : X.HB a R S.r →ₗ[R] S.B s x R :=
  e.along.pullB R S.r e.pt

lemma planeLine (e : S.Enters u s x a) (hx : s x = (z : ℂ)) :
    r.pt a = S.planeLine z := by
  rw [← S.place_pt hx, ← e.place, Scheme.pt.pt_comp, e.pt]

lemma pull_eq (e : S.Enters u s x a) (hx : s x = (z : ℂ)) (v) :
    e.pull R (u.pullB R S.r (e.planeLine hx) v) = S.enter R hx v := by
  rw [enter_apply, ← e.comp, Cell.Along.pullB_comp' _ _ e.pt (e.planeLine hx)]

lemma pull_ev (e : S.Enters u s x a) (hx : s x = (z : ℂ))
    {q : C(P, A.pt ℂ)} {q' : C(P, S.C.S.pt ℂ)} (h : ∀ t, r.pt (q t) = q' t)
    {p : P} (hp : q p = a) (hp' : q' p = S.planeLine z) (v) :
    e.pull R (X.evB R S.r q p hp (u.probePull R S.r h v)) =
      S.enter R hx (S.atLine.evB R S.r q' p hp' v) := by
  rw [u.evB_probePull_eq_pullS _ _ h p hp hp' (e.planeLine hx)]
  exact e.pull_eq ..

end Enters

variable {a b : A.pt ℂ}

lemma trip_ev [StiffGeometry] (hx : s x = (z : ℂ)) (hy : t y = (w : ℂ))
    (hu : u.IsCart) (e : S.Enters u s x a) (e' : S.Enters u t y b)
    (γ : Path z w) (q : C(P, A.pt ℂ)) (j : C(I, P))
    (hγ : ∀ t, r.pt (q (j t)) = S.planeLine (γ t))
    {p p' : P} (hp : q p = a) (hp' : q p' = b) (h₀ : j 0 = p) (h₁ : j 1 = p') (v) :
    S.trip R hx hy (.mk γ) (e.pull R (X.evB R S.r q p hp v)) =
      e'.pull R (X.evB R S.r q p' hp' v) := by
  let c : C(P, S.C.S.pt ℂ) := ⟨fun t => r.pt (q t), r.continuous_pt.comp q.continuous⟩
  have h (t) : r.pt (q t) = c t := rfl
  obtain ⟨v, rfl⟩ := (hu.bijective_probePull R S.r h).2 v
  rw [e.pull_ev R hx h hp (by rw [← h, hp]; exact e.planeLine hx),
    e'.pull_ev R hy h hp' (by rw [← h, hp']; exact e'.planeLine hy), trip_enter]
  exact congrArg _ (S.stiff.tr_ev _ _ γ c j hγ h₀ h₁ v)

lemma bijective_ev_pull [StiffGeometry] (hx : s x = (z : ℂ))
    (hu : u.IsCart) (e : S.Enters u s x a)
    [CompactSpace P] [T2Space P]
    (q : C(P, A.pt ℂ)) (j : C(P, S.base.plane))
    (hj : ∀ t, r.pt (q t) = S.planeLine (j t))
    (p : P) (hp : q p = a) (hc : Collapses p) :
    Function.Bijective (fun v => e.pull R (X.evB R S.r q p hp v)) := by
  let d := S.planeLine.comp j
  have h (t) : r.pt (q t) = d t := hj t
  have hz : d p = S.planeLine z := by rw [← h, hp]; exact e.planeLine hx
  rw [← (hu.bijective_probePull R S.r h).of_comp_iff, Function.comp_def]
  simp only [e.pull_ev R hx h hp hz]
  exact (S.enter R hx).bijective.comp (S.stiff.bijective R S.r j p hc hz)

/-- Enters in a chart; specify the point e.g. `Sp.qLine t`. -/
abbrev entersChart {c : S.Chart} {t : k} (h : S.At c x t)
    {a : (Sp (Polynomial ℚ)).pt ℂ} (ha : Sp.qLine (s t) = a) :
    S.Enters (S.chartLine c) s x a where
  f := _
  along := S.ptChart h
  place := h
  comp := S.ptChart_line h
  pt := by
    rw [Sp.map_pt, Sp.toRingHom_pt, ← ha]
    apply Sp.qLine.symm.injective
    rw [Sp.qLine.symm_apply_apply, Sp.qLine_symm_apply]
    simp

abbrev entersAff (hx : s x = (z : ℂ)) :
    S.Enters (S.chartLine S.C.aff) s x (Sp.qLine z) :=
  S.entersChart (S.at_aff x) (by rw [hx])

lemma walk_aff [StiffGeometry] (hx : s x = (z : ℂ))
    (γ : Path S.base.anchor z) (q : C(P, (Sp (Polynomial ℚ)).pt ℂ)) (j : C(I, P))
    (hγ : ∀ t, q (j t) = Sp.qLine (γ t))
    {p p' : P} (hp : q p = Sp.qLine S.base.anchor) (hp' : q p' = Sp.qLine z)
    (h₀ : j 0 = p) (h₁ : j 1 = p') (v) :
    S.walk R s x hx (.mk γ)
      ((S.entersAff S.based).pull R ((S.atChart _).evB R S.r q p hp v)) =
        (S.entersAff hx).pull R ((S.atChart _).evB R S.r q p' hp' v) :=
  S.trip_ev _ _ S.based hx (S.isCart_chartLine _) (S.entersAff S.based) (S.entersAff hx)
    γ q j (fun t => by rw [hγ]; exact (S.at_aff _).qLine) hp hp' h₀ h₁ v

abbrev entersOrd (hx : s x = (z : ℂ)) (ho : S.On x) :
    S.Enters S.ordLine s x (S.planeOrd z) where
  f := _
  along := S.ptOrd x ho
  place := S.ev_ord _ _
  comp := S.ptOrd_line x ho
  pt := S.ev_pt ho hx

abbrev ordProbe : C(S.base.plane, (Sp S.R).pt ℂ) :=
  ⟨S.planeOrd, S.planeOrd.continuous⟩

lemma trip_ord [StiffGeometry] (hx : s x = (z : ℂ)) (hy : t y = (w : ℂ))
    (ox : S.On x) (oy : S.On y) (γ : πpath z w) (v) :
    S.trip R hx hy γ ((S.ptOrd x ox).pullB R S.r (S.ev_pt ox hx) v) =
      (S.ptOrd y oy).pullB R S.r (S.ev_pt oy hy)
        ((S.stiffOrd S.ordProbe).tr R S.r γ v) := by
  induction γ with | mk γ =>
    obtain ⟨v, rfl, -⟩ := (S.stiffOrd S.ordProbe).trPath_exists R S.r γ v
    rw [Cell.Stiff.tr_path]
    exact S.trip_ev _ _ hx hy S.isCart_ordLine (S.entersOrd hx ox) (S.entersOrd hy oy)
      γ (S.ordProbe.comp γ.toContinuousMap) (.id _) (fun _ => rfl)
      (p := 0) (p' := 1) (congrArg S.ordProbe γ.source) (congrArg S.ordProbe γ.target) rfl rfl v

lemma walk_ord [StiffGeometry] (hx : s x = (z : ℂ))
    (ox : S.On x) (γ : πpath S.base.anchor z) (v) :
    S.walk R s x hx γ ((S.ptOrd S.a S.here).pullB R S.r (S.ev_pt S.here S.based) v) =
      (S.ptOrd x ox).pullB R S.r (S.ev_pt ox hx)
        ((S.stiffOrd S.ordProbe).tr R S.r γ v) :=
  S.trip_ord ..

open TopologicalSpace

variable {S} {c : S.Chart} {g : ℂ → ℂ} {U : Opens ℂ} {f : C(U, S.base.plane)}

abbrev Local.enters (h : S.Local c g U f) (w : U) :
    S.Enters (S.chartLine c) (RingHom.id ℂ) (f w : ℂ) (Sp.qDisk U w) :=
  S.entersChart (h w).2 rfl

lemma Param.walk_local [StiffGeometry] (h : S.Param c g)
    {t : ℂ} (ht : g t = (z : ℂ)) (γ : πpath S.base.anchor z) (v : S.hereB R) :
    ∃ (U : Opens ℂ) (_ : t ∈ U) (f : C(U, S.base.plane)) (hf : S.Local c g U f)
      (b : (S.atChart c).probeB (Sp.qDisk U) R S.r),
      ∀ w : U, (hf.enters w).pull R ((S.atChart c).evB R S.r (Sp.qDisk U) w rfl b) =
        S.walk R (RingHom.id ℂ) (f w : ℂ) rfl (γ.trans (direct z (f w))) v := by
  obtain ⟨v, rfl⟩ := (S.enter R S.based).surjective v
  obtain ⟨δ, hδ, e⟩ := S.exists_probe_direct z
  obtain ⟨U, f, htU, hf, hd⟩ := h.exists_local ht hδ
  obtain ⟨b, hb⟩ := e f hd R S.r (S.stiff.tr R S.r γ v)
  have eq (t) : c.inc.pt (Sp.qDisk U t) = (S.planeLine.comp f) t := hf.probe t
  refine ⟨U, htU, f, hf, (S.chartLine c).probePull R S.r eq b, fun w => ?_⟩
  rw [(hf.enters w).pull_ev R (z := f w) rfl eq rfl rfl, walk_enter, Cell.Stiff.tr_trans_apply]
  exact congrArg (S.enter (s := RingHom.id ℂ) (z := f w) R rfl) (hb w)

end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
