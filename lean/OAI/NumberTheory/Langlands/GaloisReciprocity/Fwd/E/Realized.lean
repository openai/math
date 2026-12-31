module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Macro
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.SplitOff.ProfileSplit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.GasJoin
import OAI.NumberTheory.Langlands.UltraLimit.UltraTitsBridge

/-! The macro room realizes each micro engine, via prefix isometry of rays. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

variable {n : ℕ}

namespace Station.State

open Probability.Langlands

variable {e : Station P} (y : e.State)

lemma split (u : e.Healthy) (h : n ≤ e.m) :
    SplitOff (auxSelect e.W (Fin.castLEEmb h))
      (y.kit.pool (wireLevel n) 1 1)
      (y.kit.pool (wireLevel e.m) 1 1) := by
  have a := SplitOff.profile_diag u.noise.toExact u.physical (wireLevel e.m) (Fin.castLEEmb h) 0
  rw [show (0 : Fin e.m → ℝ) ∘ ⇑(Fin.castLEEmb h) = 0 from rfl, Cov.diag_zero, Cov.diag_zero] at a
  exact a.prod a

/-- Unit or scaled rays. -/
lemma dist_print (u : e.Healthy) (h : n ≤ e.m)
    {ι : Type} (T : Stage e.g.S ι y.A)
    (d d' : T.Flag (y.kit.Lab (Fin n))) :
    dist (T.base y.bath + y.printBig T.toScreen d) (T.base y.bath + y.printBig T.toScreen d') =
      dist (T.base (y.water n 1) + d) (T.base (y.water n 1) + d') := by
  rw [printBig, printBig, dite_eq_left h, dite_eq_left h]
  exact u.valid.dist_adjoin_gas_split e.W _ _ (y.split u h) d d'

lemma print_scale (X : Screen e.g.S) (h : n ≤ e.m) (d : X.Flag (y.kit.Lab (Fin n))) (t : ℝ) :
    y.printBig X (d.scale t) = (y.printBig X d).scale t := by
  rw [printBig, printBig, dite_eq_left h, dite_eq_left h, Rack.run_scale]

end Station.State

variable {f : Farm P U} {y : f.State} {v : Visit y}

lemma Farm.fits (f : Farm P U) (n : ℕ) : ∀ᶠ i in U.f, n ≤ (f i).m :=
  f.lim_m.eventually (eventually_ge_atTop _)

namespace Visit

lemma copy_star (v : Visit y) {d : v.Micro n} (h : Star U d) : Star U (v.copy d) := by
  filter_upwards [h, f.fits n] with i hi u
  rw [copy, Station.State.printBig, dite_eq_left u, Rack.law_run]
  exact hi

lemma copy_twins (v : Visit y) {d d' : v.Micro n} (h : Twins U d d') :
    Twins U (v.copy d) (v.copy d') := by
  filter_upwards [h, f.fits n] with i hi u
  rw [copy, copy, Station.State.printBig, Station.State.printBig,
    dite_eq_left u, dite_eq_left u, Rack.pairLaw_run]
  exact hi

open UltraLimit

variable {D D' : v.Movie} {ξ η : Tits (v.cal.Space (wireLevel n))}

lemma Tells.speed (h : v.Tells D ξ) :
    Tendsto (fun i => dist (D i) 0) U.f (𝓝 (dist ξ 0)) := by
  obtain ⟨_,d,rep,u⟩ := h
  refine (TitsRep.speed rep).congr' ?_
  filter_upwards [u, f.fits n] with i hi hn
  rw [hi, copy, Station.State.printBig, dite_eq_left hn,
    Pi.one_apply, NNReal.coe_one, one_mul, radialEnd_speed]
  symm
  simpa only [Rack.run_zero] using (v.stage i).dist_run ((y i).enlarge hn) (d i) 0

lemma Tells.rays (h : v.Tells D ξ) (h' : v.Tells D' η) (u : f.Healthy) (t : ℝ) :
    Tendsto (fun i => dist (v.anchor i + (D i).scale t) (v.anchor i + (D' i).scale t)) U.f
      (𝓝 (dist (ξ.ray 0 t) (η.ray 0 t))) := by
  obtain ⟨_,d,r,e⟩ := h
  obtain ⟨_,d',r',e'⟩ := h'
  refine ((r represents_zero t).tendsto_dist (r' represents_zero t)).congr' ?_
  filter_upwards [e, e', u.ok, f.fits n] with i hi hi' ui hn
  rw [hi, hi', copy, copy, anchor, ← Station.State.print_scale _ _ hn,
    ← Station.State.print_scale _ _ hn, (y i).dist_print ui hn, Pi.one_apply, NNReal.coe_one,
    one_mul, radialEnd_ray, radialEnd_ray]
  simp only [Score2.coneAdd_eq, Score2.dilate_eq]
  rfl

end Visit

lemma Twins.stars {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
    [∀ i, CutOK (L i)] {d d' : Film L} (h : Twins U d d') :
    Star U d ∧ Star U d' := by
  constructor
  · filter_upwards [h] with i hi
    rw [((d i).realizes_fst (d' i)).law, Score.law_pairGrid, hi]
    simp
  · filter_upwards [h] with i hi
    rw [((d i).realizes_snd (d' i)).law, Score.law_pairGrid, hi]
    simp

namespace Cast

variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] (c : Cast v n M)

theorem realized (u : f.Healthy) :
    c.engine.Realized U v.anchor c.tell where
  mass := c.valid.eventually.mono fun i hi =>
    ((v.stage i).rk_top _).trans hi.rank
  star h := h.1
  speed h := Visit.Tells.speed h
  rays h h' t _ := Visit.Tells.rays h h' u t
  single b m x hx := by
    obtain ⟨d,rep,g⟩ := c.exhibit.normal b (fun _ : Fin 1 => m)
      (x := fun _ => x) (linearIndependent_unique_iff.mpr hx)
    have s : Star U d := by simpa only [Star, Nat.cast_one] using g
    exact ⟨_, v.copy_star s, _, rep, .of_forall fun _ => rfl⟩
  twins m x z h := by
    obtain ⟨d,d',r,r',g⟩ := c.exhibit.iid .low m m h
    have tw := v.copy_twins g
    exact ⟨_,_, ⟨tw.stars.1, d, r, .of_forall fun _ => rfl⟩,
      ⟨tw.stars.2, d', r', .of_forall fun _ => rfl⟩, tw⟩

end Cast

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
