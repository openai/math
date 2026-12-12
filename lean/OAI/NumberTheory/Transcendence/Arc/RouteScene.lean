module

public import OAI.NumberTheory.Transcendence.Arc.RouteLabels
public import OAI.NumberTheory.Transcendence.Arc.Preparation
public import OAI.NumberTheory.Transcendence.Curves.Taylor.TransferChart
import OAI.NumberTheory.Transcendence.Shared.JetMatHeight

/-!
# Arithmetic slot and embedding scenes on the route

Take the modular frame cover and a transfer kernel. Slots are the
spots at the source-coordinate fiber. At each embedding of interest
we have a terrain on this slot, using the transfer kernel for coordinates
and lifting and transporting along paths. We verify all the gauges,
match with the tags to produce the scene for the given path.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc.Family

open Curves Matrix Cover

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

open Filter MatrixApprox Kernel Continuation Groups
open Real (exp)

def EdgeBound (F : Family A α V) (n : ℕ) (v : V) (C : ℝ) : Prop :=
  ∀ {x y : U (L.poles (F.ι v))} {r} (u : A.Fiber (F.ι v) x),
    1 ≤ r → Edge (exp r) x y →
      MatSmall (C * r) (holMat F.ω n (A.lift (direct x y) u)).val

lemma eventually_edgeBound (F : Family A α V) (n) (v) :
    ∀ᶠ C : ℕ in atTop, F.EdgeBound n v C := by
  obtain ⟨c,hc⟩ := A.holMat_growth F.ω n (F.ι v)
  filter_upwards [eventually_ge_atTop c] with C hC x y r u hr e i j
  have h : 2 ≤ exp r := by linarith [Real.add_one_le_exp r]
  rw [Real.exp_nat_mul]
  exact (hc _ h _ _ e u i j).trans (pow_le_pow_right₀ (by linarith) hC)

namespace Route

variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}


def centers : Finset qbar := {R.ρ (A.z R.x), R.ρ (A.z R.y)}

lemma source_ne : L.d.eval (A.z R.x) ≠ 0 := (A.eval_isUnit R.x).ne_zero

variable (T : s.E.Transfer) {C H : ℝ}

abbrev Tame (C H : ℝ) :=
  T.Bound R.ρ (A.z R.x) R.centers m C H

def slot : Slot (Word α n) m where
  S := R.Spot s R.x
  write := Matrix.of fun i u => T.series true (R.tag s R.x u).val i.val
  read := Matrix.of fun u i => T.series false (R.tag s R.y u).val i.val

lemma slot_card : Fintype.card (R.slot s T).S = A.deg * Fintype.card (Sheet (Word α n) m) := by
  have hs := s.E.card_fiber
    (show L.d.eval₂ R.ρ (R.ρ (A.z R.x)) ≠ 0 from
      (A.eval_isUnit (R.x.extend R.ρ)).ne_zero)
  rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card] at hs
  exact hs

lemma slot_controlled (hc : (A.deg : ℝ) ≤ C) (ht : R.Tame s T C H) :
    (R.slot s T).Controlled t C H where
  card := by rw [slot_card, Nat.cast_mul]; gcongr
  height_write l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro i u j hj
    exact T.coeff_mem _ _ _ _ true (R.tag s R.x u).val
      (by rw [(R.tag s R.x u).property]; simp [centers]) i _ hj.le
  height_read l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro u i j hj
    exact T.coeff_mem _ _ _ _ false (R.tag s R.y u).val
      (by rw [(R.tag s R.y u).property]; simp [centers]) i _ hj.le
  invariant g :=
    ⟨R.spotsPerm s g _, fun i u => T.map_series_of _ _ _ _ _ _
      (R.tag_gk s g (R.src (R.valid g)) u)
      (fun b => (R.spotsPerm_apply s g _ i b).symm),
      fun u i => T.map_series_of _ _ _ _ _ _
        (R.tag_gk s g (R.dst (R.valid g)) u)
        (fun b => (R.spotsPerm_apply s g _ i b).symm)⟩

variable (h : t.valid τ)

def terrain (h : t.valid τ) :
    Terrain (Word α n) (R.slot s T).S (L.poles (F.ι (R.low τ))) where
  F x := s.E.Fiber (F.ι (R.low τ)) x
  chart := T.chart (R.view s h R.x)
  act p := s.E.monodromy p
  tr p u := holMat F.ω n (A.lift p (pullFiber s.proj u))

lemma moderate (ht : R.Tame s T C H) (he : F.EdgeBound n (R.low τ) C) :
    (R.terrain s T h).Moderate t.grade C H where
  refl := s.E.monodromy_refl
  trans p q := Equiv.ext (s.E.monodromy_trans p q)
  refl_tr x u := by
    simp only [terrain, lift_refl, holMat_cast, holMat_refl]
  trans_tr p q u := by
    change holMat F.ω n (A.lift _ (pullFiber s.proj u)) =
      holMat F.ω n (A.lift q (pullFiber s.proj (s.E.monodromy p u))) * holMat F.ω n (A.lift p _)
    erw [lift_trans, holMat_cast, holMat_trans, ← monodromy_pull]
  upper p u := by rw [R.grade]; exact F.holMat_tri _ _
  analytic_write x u i := T.analytic_K_direct true x u (R.view s h _ i).val
  analytic_read x u i := T.analytic_K_direct false x u (R.view s h _ i).val
  analytic x u := A.analytic_forward F.ω n x (pullFiber s.proj u) (by simp)
  chart_small hr hx := ht.chart_small rfl (R.view s h _) (zero_le_one.trans hr) hx
  tr_small u := he (pullFiber s.proj u)

omit [NeZero m] in
lemma transportGL_cast {v : V} {x y x' y' : A.Pt (F.ι v)}
    (p : πpath x y) (hx : x' = x) (hy : y' = y) (a) :
    (F.b v).transportGL (ZMod m) n (F.b v) a (p.cast hx hy) =
    (F.b v).transportGL (ZMod m) n (F.b v) a p := by
  subst x' y'; simp

def entrance (τ : GQ) (z : Sol (RingHom.id k) A) (e : Endpoint (Word α n))
    (u : Sheet (Word α n) m) :=
  F.label s (R.low τ) z (e.orient τ m * u)

variable (p : πpath (F.mark (R.low τ) R.x) (F.mark (R.low τ) R.y))

section

variable [Curves.Perfect] [CurveTopo]

lemma matches_projection
    (q : πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _))
    (hq : q.map (A.projC _) = p) :
    (R.terrain s T h).Match (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p
      (F.transport n _ q) := by
  have hs : q.map (A.projC _) = p.cast rfl rfl := by simpa using hq
  have hl := A.lift_unique p (F.pin _ _) (F.pin _ _) q hs
  have hm := A.monodromy_eq p (F.pin _ _) (F.pin _ _) q hs
  constructor
  · intro u
    change holMat F.ω n (A.lift p (pullFiber s.proj (F.label s _ R.x _))) = _
    erw [pullFiber_label, hl, holMat_cast]
    exact (R.dR_transport h q).symm
  · intro u' u
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) ↔ _
    rw [← (s.label (F.b (R.low τ)) _).injective.eq_iff,
      FrameSheet.label_apply, FrameSheet.label_apply,
      ← monodromy_pull, FrameSheet.tag_monodromy_same, pullFiber_label, pullFiber_label,
      tag_label, tag_label, hl, Prod.mk.injEq, and_iff_right hm.symm]
    erw [transportGL_cast (F := F) (n := n) (m := m) q _ _ _]
    rw [Transition.step, transport, PathBasis.map_transportGL, mul_assoc, mul_assoc,
      eq_inv_mul_iff_mul_eq]

lemma matches_or :
     (∀ u' u, R.entrance s τ R.y t.dst u' ≠
        (R.terrain s T h).act p (R.entrance s τ R.x t.src u)) ∨
      ∃ g ∈ t.moves τ, (R.terrain s T h).Match
        (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p g := by
  by_cases he : A.monodromy p (F.pin _ R.x) = F.pin _ R.y
  · let q := (A.lift p (F.pin _ R.x)).cast rfl (congrArg Subtype.val he.symm)
    right
    refine ⟨_, R.moves h q, R.matches_projection s T h p q ?_⟩
    change q.map _ = _
    dsimp only [q]
    rw [Path.Homotopic.Quotient.map_cast, proj_lift, Path.Homotopic.Quotient.cast_cast]
    change p.cast rfl rfl = p
    simp
  · left
    intro u' u e
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) at e
    have := congrArg (pullFiber s.proj) e.symm
    rw [← monodromy_pull, pullFiber_label, pullFiber_label] at this
    exact he this

end

lemma taylor_local (z e u v) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries ((R.terrain s T h).localMat _ (R.entrance s τ z e u) w) v) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) v) := by
  change taylorSeries _
    (fun w => glEntries (A.forward F.ω n _ (pullFiber s.proj (F.label s _ z _)) w) v) = _
  rw [pullFiber_label]
  exact R.taylor_forward h z v

lemma taylor_write (i u) :
    taylorSeries (F.mark (R.low τ) R.x)
      ((R.terrain s T h).localWrite _ (R.entrance s τ R.x t.src u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).write i u) :=
  (T.taylor_K_direct true _ _ _).trans (T.map_series_of (emb τ) true _ _ _ _
    (R.tag_low s h (R.src h) u) (fun b => (R.view_apply s h _ i b).symm)).symm

lemma taylor_read (u i) :
    taylorSeries (F.mark (R.low τ) R.y)
      ((R.terrain s T h).localRead _ (R.entrance s τ R.y t.dst u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).read u i) :=
  (T.taylor_K_direct false _ _ _).trans (T.map_series_of (emb τ) false _ _ _ _
    (R.tag_low s h (R.dst h) u) (fun b => (R.view_apply s h _ i b).symm)).symm

def linePath (v) : πpath (F.mark v R.x) (F.mark v R.y) :=
  (R.γ v).map (A.projC _)

def scene [Curves.Perfect] [CurveTopo] (h : t.valid τ)
    (ht : R.Tame s T C H) (he : F.EdgeBound n (R.low τ) C)
    {B δ : ℝ} (hg : Geometry (L.poles (F.ι (R.low τ))) B)
    {l : ℕ} {w : ℕ → qbar} {z : ℕ → U (L.poles (F.ι (R.low τ)))}
    (hw : ∀ i, emb τ (w i) = z i) (hc : Chain B δ l z)
    (hz : Traces (R.linePath (R.low τ)) l z) :
    (R.slot s T).Scene t (R.hol R.x) (R.hol R.y)⁻¹ τ B δ l w C H where
  A := _
  geom := hg
  T := R.terrain s T h
  moderate := R.moderate s T h ht he
  x := _
  y := _
  a := R.entrance s τ R.x t.src
  b := R.entrance s τ R.y t.dst
  z := z
  chain := hc
  base := hw
  path := _
  traces := hz
  target e := by
    have hg' : t.target = F.transport n (R.low τ) (R.γ _) := by rw [R.target, e, low_one]
    rw [hg']
    exact R.matches_projection s T h _ _ rfl
  moves p := R.matches_or s T h p
  write := R.taylor_write s T h
  read := R.taylor_read s T h
  hol := R.taylor_local s T h R.x t.src
  hol' u v := by
    simp only [glEntries_inv]
    exact R.taylor_local s T h R.y t.dst u _

end Route
end OAI.NumberTheory.Transcendence.Arc.Family
