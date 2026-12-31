module

import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
public import OAI.NumberTheory.Langlands.LatticeModifications.SeedArc
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Sun
public import OAI.NumberTheory.Langlands.LatticeModifications.MerThrough

/-!
# Witt line scaling and chords
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Osc

open _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G} (Q : Osc F) {Q' : Osc F}

def note : Q.W →+* Q.WB := Witt.WB.of

def tecla : Q.B →*₀ Q.WB := Witt.WB.teich G.p

lemma mem_bracket (s) (x : Q.W) :
    x ∈ Q.bracket s ↔ ‖Q.note x‖ ≤ Real.exp (-s) :=
  Tags.mem_integralDepth_iff_mer _

lemma exists_note {x : Q.WB} {s : ℝ} (hs : 0 ≤ s) (hx : ‖x‖ ≤ Real.exp (-s)) :
    ∃ w ∈ Q.bracket s, Q.note w = x := by
  obtain ⟨w, rfl⟩ := (Witt.WB.norm_le_one_iff x).mp
    (hx.trans (Real.exp_le_one_iff.mpr (by linarith)))
  exact ⟨w,(Q.mem_bracket ..).mpr hx,rfl⟩

lemma note_inj : Function.Injective Q.note := Witt.WB.of_injective

lemma norm_tecla (x) : ‖Q.tecla x‖ = ‖x‖ := Witt.WB.norm_teich _

variable {Q} (f : Hom Q Q')

lemma Hom.wb_note (x) : f.wb (Q.note x) = Q'.note (f.w x) :=
  f.wb_of x

lemma Hom.wb_tecla (x) : f.wb (Q.tecla x) = Q'.tecla (f.app x) :=
  Witt.WB.map_teich ..

lemma tecla_scale {x : Q.W} {d d'} (hx : x ∈ Q.bracket d)
    {u : Q.B} (hu : ‖u‖ ≤ Real.exp (d-d')) :
    ‖Q.tecla u * Q.note x‖ ≤ Real.exp (-d') := by
  refine (norm_mul_le ..).trans ?_
  rw [norm_tecla]
  calc
    _ ≤ Real.exp (d-d') * Real.exp (-d) :=
      mul_le_mul hu ((Q.mem_bracket ..).mp hx) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma exists_scale {x : Q.W} {d d' : ℝ} (hx : x ∈ Q.bracket d)
    (hd' : 0 ≤ d') {u : Q.B} (hu : ‖u‖ ≤ Real.exp (d-d')) :
    ∃ y ∈ Q.bracket d', Q.note y = Q.tecla u * Q.note x :=
  Q.exists_note hd' (tecla_scale hx hu)

lemma scale_map {y x : Q.W} {u : Q.B} (e : Q.note y = Q.tecla u * Q.note x) :
    Q'.note (f.w y) = Q'.tecla (f.app u) * Q'.note (f.w x) := by
  rw [← f.wb_note, e, map_mul, f.wb_tecla, f.wb_note]

lemma Hom.w_incl (f : Hom Q Q') (x) : f.w (Q.incl.w x) = Q'.incl.w x := by
  rw [← RingHom.comp_apply, ← Hom.w_comp, Hom.comp_incl]

lemma Hom.w_back (f : Hom Q F.osc) (x) : f.w (Q.incl.w x) = x := by
  rw [f.w_incl, Hom.incl_osc,Hom.w_id]; rfl

end Wall.Osc

namespace FieldSetup.Scope.Rig

open AlgebraicGeometry.Langlands

open Wall Gale Set Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    (l : S.Scope p) (X : Sheet p)

/-- Include a sheet scalar into the oscillator. -/
def liftB : X.A →+* (Band l X).B := (Ban.of (K₀ p) X.A).toRingHom

lemma liftB_eval (s : X.Pt) (u : X.A) : (voice l X s).app (liftB l X u) = s u :=
  Ban.eval_of s u

lemma liftB_norm {u : X.A} {d : ℝ} (h : ∀ s : X.Pt, ‖s u‖ ≤ Real.exp d) :
    ‖liftB l X u‖ ≤ Real.exp d := by
  change ‖Ban.of (K₀ p) X.A u‖ ≤ _
  exact (Ban.norm_le_iff (Real.exp_pos _).le).mpr fun s => by rw [Ban.eval_of]; exact h s

/-- Scale an offset by Teich of the parameter, with sufficient conditions
for depth after evaluation. -/
lemma stretch {x : WI p} {d d' : ℝ} (hx : x ∈ iDep p d)
    (hd' : 0 ≤ d') {u : X.A} (hu : ∀ s : X.Pt, ‖s u‖ ≤ Real.exp (d-d')) :
    ∃ y ∈ (Band l X).bracket d',
      (∀ s : X.Pt, s u = 1 → (voice l X s).w y = x) ∧
      (∀ (s : X.Pt) (e), ‖s u‖ ≤ Real.exp (d-e) → (voice l X s).w y ∈ iDep p e) := by
  have hc : (Band l X).incl.w x ∈ (Band l X).bracket d := (Band l X).incl.w_bracket _ hx
  obtain ⟨y,hy,e⟩ := Osc.exists_scale hc hd' (liftB_norm l X hu)
  have m (s : X.Pt) := Osc.scale_map (voice l X s) e
  simp only [Osc.Hom.w_back] at m
  refine ⟨y,hy,fun s hs => ?_,fun s r hs => ?_⟩
  · apply l.field.osc.note_inj
    rw [m,liftB_eval l X s u,hs,map_one,one_mul]
  · exact (l.field.osc.mem_bracket r _).mpr (by rw [m,liftB_eval l X s u]; exact Osc.tecla_scale (d := d) hx hs)

variable {Ξ : Type}

/-- A mixed chord through offsets `w`. -/
structure Gliss (θ : ℝ) (a b : Ξ → ℝ) (w : Ξ → WI p) where
  domain : Sheet p
  u : Ξ → (Band l domain).W
  soft : ∃ s > 0, ∀ i, u i ∈ (Band l domain).bracket s
  center : domain.Pt
  center_eq : (voice l domain center).w ∘ u = w
  mix {f ε} (h : Majorant domain f center ε)
    {lo hi : ℝ}
    (left : ∀ t : domain.Pt,
      (∀ i, (voice l domain t).w (u i) ∈ iDep p (a i)) → lo ≤ f t)
    (right : ∀ t : domain.Pt,
      (∀ i, (voice l domain t).w (u i) ∈ iDep p (b i)) → hi ≤ f t) :
    (1-θ)*lo + θ*hi ≤ f center + 2*ε

namespace Gliss

variable {L R L' R' θ η : ℝ} {a b d : Ξ → ℝ}

private lemma via (ht : θ ∈ Ioo 0 1) (hl : 0 < L) (hr : 0 < R)
    (eq : (1 - θ)*L = θ*R)
    (hl' : L < L') (hr' : R < R') (n : Ξ → ℤ)
    (he : 0 < η) (depth : ∀ v ∈ Icc (-L') R', ∀ i, η ≤ d i + v*(n i))
    (left : ∀ᶠ v in 𝓝[>] (-L), ∀ i, a i ≤ d i + v*(n i))
    (right : ∀ᶠ v in 𝓝[>] R, ∀ i, b i ≤ d i + v*(n i))

    {w} (hw : ∀ i, w i ∈ iDep p (d i)) : Nonempty (Gliss l θ a b w) := by
  have h : Separated ({0} : Finset (K₀ p)) 1 := by constructor <;> simp_all
  obtain ⟨g⟩ := sun h hl hr hl' hr'
  have inn (s : g.X.Pt) : Real.exp (-R') ≤ ‖s g.T‖ := by simpa using g.inner s 0 (by simp)
  have unit : IsUnit g.T := (Affinoid.isUnit_iff (K₀ p) _).mpr fun s =>
    norm_pos_iff.mp ((Real.exp_pos _).trans_le (inn s))
  let u (i) : g.X.A := (unit.unit ^ n i).val
  have ev (i) (s : g.X.Pt) : s (u i) = s g.T ^ n i := by
    have e := map_zpow (Units.map s.toMonoidHom) unit.unit (n i)
    simpa only [Units.coe_map, Units.val_zpow_eq_zpow_val,u] using! congrArg Units.val e
  have norm (i) (s : g.X.Pt) {v r} (hv : ‖s g.T‖ = Real.exp (-v))
      (hr : r ≤ d i + v*(n i)) :
      ‖s (u i)‖ ≤ Real.exp (d i - r) := by
    rw [ev,norm_zpow,hv,← Real.rpow_intCast,← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by linarith)

  have bound i (s : g.X.Pt) : ‖s (u i)‖ ≤ Real.exp (d i - η) := by
    obtain ⟨v,hv⟩ : ∃ v, ‖s g.T‖ = Real.exp (-v) :=
      ⟨-Real.log ‖s g.T‖,by rw [neg_neg,Real.exp_log ((Real.exp_pos _).trans_le (inn s))]⟩
    refine norm i s hv (depth v ?_ i)
    have l := Real.exp_le_exp.mp (hv.symm.le.trans (g.outer s))
    have r := Real.exp_le_exp.mp ((inn s).trans_eq hv)
    exact ⟨by linarith,by linarith⟩
  choose y hy c e using fun i => stretch l g.X (hw i) he.le (bound i)
  refine ⟨⟨g.X,y,⟨_,he,hy⟩,g.t,funext (fun i => c i g.t ?_),?_⟩⟩
  · rw [ev,g.origin,one_zpow]
  intro f ε h lo hi low high
  refine g.chord h ht (by simpa using eq) ?_ ?_
  · simpa using left.mono (show ∀ v, _ → ∀ s : g.X.Pt, ‖s g.T‖ = Real.exp (-v) → lo ≤ f s from
      fun _ m s hs => low s fun i => e i s _ (norm i s hs (m i)))
  · filter_upwards [right] with v m s hs
    exact high s fun i => e i s _ (norm i s (by simpa using hs) (m i))

theorem straight {d₀ L₀ R₀ : ℝ} (hl : 0 < L₀) (hr : L₀ < R₀)
    (ht : θ ∈ Ioo 0 1) (eq : d₀ = (1-θ)*L₀ + θ*R₀)
    {w : Ξ → WI p} (hw : ∀ i, w i ∈ iDep p d₀) :
    Nonempty (Gliss l θ (fun _ => L₀) (fun _ => R₀) w) := by
  have left : 0 < d₀-L₀ := by rw [eq]; nlinarith [ht.1]
  have right : 0 < R₀-d₀ := by rw [eq]; nlinarith [ht.2]
  refine via l ht left right ?_ (L' := d₀-L₀/2) (R' := R₀-d₀+1) (by linarith)
    (by linarith) (fun _ => 1) (d := fun _ => d₀) (half_pos hl) ?_ ?_ ?_ hw
  · rw [eq]; ring
  · intro v hv i
    push_cast
    linarith [hv.1]
  · filter_upwards [self_mem_nhdsWithin] with v hv i
    change -(d₀-L₀) < v at hv
    push_cast; linarith
  · filter_upwards [self_mem_nhdsWithin] with v hv i
    change R₀-d₀ < v at hv
    push_cast; linarith

theorem exists_of_strict [Finite Ξ] (ht : θ ∈ Ioo 0 1)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : ∀ i, (1-θ)*a i + θ*b i < d i)
    {w} (hw : ∀ i, w i ∈ iDep p (d i)) :
    Nonempty (Gliss l θ a b w) := by
  have enough : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ < a i ∧ δ < b i ∧
      δ < d i - ((1-θ)*a i + θ*b i) := by
    apply eventually_all.mpr
    intro i
    exact (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (ha i))).and
      (eventually_nhdsWithin_of_eventually_nhds ((gt_mem_nhds (hb i)).and
        (gt_mem_nhds (sub_pos.mpr (h i)))))
  obtain ⟨δ,bound,pos⟩ := (enough.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  change 0 < δ at pos
  let n (i) := ⌊(b i - a i) / δ⌋
  have hL : 0 < θ * δ := mul_pos ht.1 pos
  have hR : 0 < (1-θ) * δ := mul_pos (sub_pos.mpr ht.2) pos
  have h₁ : ∀ᶠ v in 𝓝 (-(θ * δ)), ∀ i, a i < d i + v*(n i) := by
    apply eventually_all.mpr
    intro i
    refine (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds ?_)

    change a i < d i + _ * _
    dsimp only [id]
    have m : n i * δ ≤ b i - a i := (le_div_iff₀ pos).mp (Int.floor_le _)
    linarith only [mul_le_mul_of_nonneg_left m ht.1.le, h i]
  have h₂ : ∀ᶠ v in 𝓝 ((1-θ)*δ), ∀ i, b i < d i + v*(n i) := by
    apply eventually_all.mpr
    intro i
    refine (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds ?_)
    change b i < d i + _ * _
    dsimp only [id]
    have m : b i - a i < (n i + 1) * δ := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one _)
    linarith only [mul_le_mul_of_nonneg_left m.le (sub_pos.mpr ht.2).le, (bound i).2.2, hL]
  obtain ⟨g,g₁,g₂⟩ := ((h₁.filter_mono (show 𝓝[<] (-(θ*δ)) ≤ 𝓝 _ from nhdsWithin_le_nhds)).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  obtain ⟨r,r₁,r₂⟩ := ((h₂.filter_mono (show 𝓝[>] ((1-θ)*δ) ≤ 𝓝 _ from nhdsWithin_le_nhds)).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  refine via l ht hL hR (by ring) (show θ * δ < -g by linarith [show g < -(θ*δ) from g₂]) r₂ n pos ?_ ?_ ?_ hw
  · rintro v ⟨lo,hi⟩ i
    rw [neg_neg] at lo
    by_cases e : 0 ≤ (n i : ℝ)
    · exact ((bound i).1.trans (g₁ i)).le.trans (by gcongr)
    · exact ((bound i).2.1.trans (r₁ i)).le.trans
        (add_le_add le_rfl (mul_le_mul_of_nonpos_right hi (not_le.mp e).le))
  · exact (h₁.filter_mono (show 𝓝[>] _ ≤ 𝓝 _ from nhdsWithin_le_nhds)).mono fun _ k i => (k i).le

  · exact (h₂.filter_mono nhdsWithin_le_nhds).mono fun _ k i => (k i).le
