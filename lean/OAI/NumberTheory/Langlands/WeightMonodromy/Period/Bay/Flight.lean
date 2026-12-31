module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Star
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Portals

/-!
# Flight of sketches

Here we close off all direct use of the passive slab.

* Still sketches grade across widths.
* Tickwise witnesses give internal families across layouts.
* In an experiment (Portal), for any finite list of driven families
  we can return a flight: samples of terminal points per tick,
  a flow between the active slabs carrying those sketches between
  the associated layouts. Still sketches come along for free.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands.Adic Sight _root_.Filter

namespace Bay

variable {r : Run} (b : Bay r)

universe u

/-- Bundle passive inputs. -/
structure Fleet where
  X : GradeSeq.{0,0} UFrame.omega
  Key : ℕ → Drift r.P.p → Type u
  R : b.Routing X
  K : ∀ i, Bank (X.sys i) (Key i)
  sound : R.Sound
  jensen : R.Jensen K

variable {b}

section

variable {X : GradeSeq.{0,0} UFrame.omega} {R : b.Routing X}
variable {α : ℕ → Type} {f : (∀ i, α i) → b.Sketch}

theorem ShowsFamily.still (h : ShowsFamily R f) (x) : Still R (f x) :=
  ⟨_, h.choose_spec x⟩

variable [CutRepAPI]

theorem ShowsFamily.internal (h : ShowsFamily R f) (hs : R.Sound)
    {s : Spool} (H : ∀ i, α i → Harbor r.P)
    (hr : ∀ x : ∀ i, α i, b.Resident s.width (fun i => H i (x i))) :
    (b.S.win s.width).Internal (fun x => f x s (fun i => H i (x i))) := by
  obtain ⟨g, h⟩ := h
  choose z hz he using fun x => h x s _ (hr x)
  simp_rw [he]
  exact R.L.internal_image (Ms := fun i u => R.line i (H i u))
    (fun x => hs.full (hr x))
    (x := fun i u m => (g i u m).flag (s.width i)) hz

theorem Still.grades {a : b.Sketch} (h : Still R a) (hs : R.Sound)
    {s t : Spool} (D : WidthDiv UFrame.omega s.width t.width)
    {θ} (hu : b.Resident s.width θ) (hv : b.Resident t.width θ) :
    b.S.Grades D (a s θ) (a t θ) := by
  obtain ⟨g, h⟩ := h
  obtain ⟨x, hx, hx'⟩ := h s _ hu
  obtain ⟨y, hy, hy'⟩ := h t _ hv
  rw [hx', hy']
  apply (R.patch θ).grades_roll (hs.patch hu) (hs.patch hv)
  · exact ⟨fun i m => (g i m).flag _, hx⟩
  · exact ⟨fun i m => (g i m).flag _, hy⟩
  · intro p
    apply X.grades_cuts D (hx p).cuts (hy p).cuts
    exact fun l => .of_forall fun i a h => (g i (p i)).rect l h

end

theorem Driven.still {F : b.Fleet} {p : ℕ → Drift r.P.p} {f : Path p → b.Sketch}
    (h : Driven F.R F.K p f) (x) : Still F.R (f x) := by
  rcases h with ⟨g, h⟩ | ⟨g, h, -⟩
  all_goals exact ⟨_, h x⟩

variable (b)

/-- A jump experiment with valid motion data. -/
structure Outing (b : Bay r) where
  q : Jump r
  p : Portal r
  valid : p.Valid q
  g : r.Mast
  m : ℕ

namespace Outing

variable {b} (o : b.Outing)

/-- Auxiliary spools. -/
abbrev src := o.q.stepS b.W₁ o.m
abbrev tgt := o.q.stepT b.W₁ o.m

def harbor (i : ℕ) (x : o.p.Ends i) : Harbor r.P :=
  ⟨o.g i, o.q.j i, o.p.st i x⟩

def ship (x : o.p.Thread) : r.Ship := fun i => o.harbor i (x i)

def target : r.Ship := r.board o.g o.q.k o.p.aim

lemma resident (x) : b.Resident o.src.width (o.ship x) :=
  b.resident_of_bright (o.q.src_bright ..)

lemma target_resident : b.Resident o.tgt.width o.target :=
  b.resident_of_bright (o.q.tgt_bright ..)

structure Flight where
  B : Batch.{0} UFrame.omega
  flow : b.S.Flow o.src.width o.tgt.width B
  x (i : ℕ) (j : B.shares i) : o.p.Ends i

namespace Flight

variable {o} (T : o.Flight)

def thread (c : T.B.Path) : o.p.Thread := fun i => T.x i (c i)

abbrev ship (c) := o.ship (T.thread c)
abbrev point (c) := o.p.point (T.thread c)

def Sends (f : o.p.Path → b.Sketch) : Prop :=
  T.flow.Carries (fun c => f (T.point c) o.src (T.ship c))
    (f o.p.c o.tgt o.target)

def Static (F : b.Fleet) : Prop :=
  ∀ f : b.Sketch, Still F.R f → T.Sends (fun _ => f)

end Flight

variable (F : b.Fleet)

/-! Rewrite Jensen sources/target as routes. -/

private theorem routeS (x) : F.R.route (o.ship x) =
    (fun i => Sight.src (F.R.home o.g) F.R.ρ o.p.tr i (x i)) := by
  funext i
  exact (F.R.src_eq _ _ _ _ (o.valid.dt i) (o.valid.gt i _)).symm

private theorem routeT : F.R.route o.target =
    Sight.tgt (F.R.home o.g) F.R.ρ o.p.tr := by
  funext i
  exact (F.R.tgt_eq _ _ _ (o.valid.dc i) (o.valid.gc i)).symm

private theorem pass :
    Pass F.R.L (F.R.home o.g) F.R.ρ o.p.tr o.src.width o.tgt.width where
  clear := Eventually.of_forall fun i => F.sound.clear _ _ (o.valid.contact i)
  ratio := Eventually.of_forall fun i => by rw [o.valid.denom]; exact o.q.step_ratio ..
  mobile := by
    refine ⟨fun i => 2 ^ r.t i,
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp r.t_ultra, ?_⟩
    filter_upwards [o.q.stepS_small b.W₁ o.m, o.q.stepT_small b.W₁ o.m] with i h k j
    have hq : 0 < (r.P.Q : ℝ) := by exact_mod_cast (r.dial_positive i).Q_pos
    exact F.sound.mobile _ (o.valid.dt i) (o.valid.dc i) (o.valid.contact i)
      ((le_div_iff₀ (by positivity)).mp h) ((le_div_iff₀ (by positivity)).mp k) _ j
  source x := o.routeS F x ▸ F.sound.full (o.resident x)
  target := o.routeT F ▸ F.sound.full o.target_resident

abbrev Requests := ∀ i, Finset (F.Key i (o.p.d i))
abbrev Trip := Travel F.R.L (F.R.home o.g) F.R.ρ o.p.tr o.src.width o.tgt.width F.K

variable {o F} {keys : o.Requests F} {f : o.p.Path → b.Sketch}

private def plane (t : o.Trip F keys) : o.Flight := ⟨t.C, t.flow, t.x⟩

variable [CutRepAPI]

private theorem send_still (t : o.Trip F keys) {g}
    (h : ∀ x, Shows F.R g (f x)) :
    (plane t).Sends f := by
  choose x hx hx' using fun c =>
    h ((plane t).point c) o.src _ (o.resident ((plane t).thread c))
  obtain ⟨y, hy, hy'⟩ := h o.p.c _ _ o.target_resident
  simp_rw [Flight.Sends, Flight.ship, hx', hy', o.routeS, o.routeT]
  exact t.ferry.carries
    (fun i _ j => (g i j).flag (o.src.width i))
    (fun i j => (g i j).flag (o.tgt.width i))
    hx hy (.of_forall fun i _ j a => (F.R.L.lens i).rect _ ((g i j).rect a))

open Classical in
private theorem send_driven (h : Driven F.R F.K o.p.d f) :
    ∀ᶠ K in atTop, ∀ t : o.Trip F K, (plane t).Sends f := by
  rcases h with ⟨g, h⟩ | ⟨g, h, hu⟩
  · exact .of_forall fun K t => send_still t h
  choose k hk using hu
  filter_upwards [eventually_ge_atTop (fun i => Finset.univ.image (k i))] with K hK t
  choose x hx hx' using fun c =>
    h ((plane t).point c) o.src _ (o.resident ((plane t).thread c))
  obtain ⟨y, hy, hy'⟩ := h o.p.c _ _ o.target_resident
  simp_rw [Flight.Sends, Flight.ship, hx', hy', o.routeS, o.routeT]
  exact t.beam
    (fun i s j => (g i (t.x i s).val j).flag (o.src.width i))
    (fun i j => (g i (o.p.c i) j).flag (o.tgt.width i))
    hx hy (.of_forall fun i j => ⟨k i j,
      hK i (Finset.mem_image_of_mem _ (Finset.mem_univ _)), fun s => hk i j _ _, hk i j _ _⟩)

theorem fly {ι : Type} [Finite ι] (family : ι → o.p.Path → b.Sketch)
    (h : ∀ i, Driven F.R F.K o.p.d (family i)) :
    ∃ T : o.Flight, T.Static F ∧ ∀ i, T.Sends (family i) := by
  classical
  obtain ⟨K, hK⟩ := (eventually_all.mpr fun i => send_driven (o := o) (h i)).exists
  obtain ⟨t⟩ := (o.pass F).travel F.K K (.of_forall F.jensen)
  refine ⟨plane t, ?_, fun i => hK i t⟩
  rintro _ ⟨_, hg⟩
  exact send_still t (fun _ => hg)

end Outing

end Bay
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
