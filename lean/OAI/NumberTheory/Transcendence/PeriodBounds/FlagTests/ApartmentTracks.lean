module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SignedProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemperatureLimit

/-!
# Apartments as tracks

`Course` is an arbitrary bounded sequence of positions. A
`Deck` (our apartment data) is just a family of charts with
the clear property (e.g. two linear readings with full
joint adaptation theorem). Along a course we have choices
of adaptation plans, which give tracks. Using the signed
three-tap form for reversed intervals and the two-tap
curtain for positive intervals, with payment. Choices of
plans can be made independently at every index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation
open Filter Topology

variable {ι : Type} {m : ValuedScale ι} {X Y : Safe m} {n : ℕ}
section
variable {g : ∀ i, AddCommGroup (X i)} {k : ∀ i, AddCommGroup (Y i)}

structure Course (m : ValuedScale ι) (n : ℕ) where
  seq : ι → Pos n
  cap : Cap m.U (fun i => ‖seq i‖)

namespace Course

@[ext] lemma ext {p q : Course m n} (h : ∀ i, p.seq i = q.seq i) : p = q := by
  cases p; cases q; cases funext h; rfl

abbrev fixed (x : Pos n) : Course m n := ⟨fun _ => x, .const _⟩

variable (p : Course m n)

abbrev b (j : Fin n) : Drop m :=
  Drop.ofCap (fun i => (p.seq i).1 j) (p.cap.of_le fun _ => Pos.b_abs _ j)

abbrev t (j : Fin n) : Drop m :=
  Drop.ofCap (fun i => (p.seq i).2 j) (p.cap.of_le fun _ => Pos.t_abs _ j)

def lim : Pos n := (fun j => (p.b j).lim, fun j => (p.t j).lim)

lemma tends : Tendsto p.seq m.U (𝓝 p.lim) :=
  (tendsto_pi_nhds.mpr fun j => (p.b j).tends).prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => (p.t j).tends)

lemma eq_lim {x} (h : Tendsto p.seq m.U (𝓝 x)) : p.lim = x :=
  tendsto_nhds_unique p.tends h

@[simp] lemma lim_fixed (x : Pos n) : (fixed (m := m) x).lim = x :=
  eq_lim _ tendsto_const_nhds

lemma cap_of_tends {u : ι → Pos n} {x} (h : Tendsto u m.U (𝓝 x)) : Cap m.U (fun i => ‖u i‖) :=
  ⟨_, h.norm.eventually (ge_mem_nhds (lt_add_one _))⟩

abbrev pos (q : ∀ i, Plan (g i) (k i) n) : Course m n where
  seq i := (q i).pos (p.seq i)
  cap := p.cap.of_le fun i => (q i).norm_pos_le _

abbrev tail (p : Course m (n+1)) : Course m n :=
  ⟨fun i => (p.seq i).tail, p.cap.of_le fun i => (p.seq i).norm_tail⟩

/-- Physical units. -/
def loc (i : ι) : Pos n :=
  (fun j => (p.seq i).1 j * m.step i, fun j => (p.seq i).2 j * m.step i)

lemma loc_eq (i) : p.loc i = m.step i • p.seq i := by
  ext <;> exact mul_comm _ _

lemma norm_loc (i) : ‖p.loc i‖ = ‖p.seq i‖ * m.step i := by
  rw [loc_eq, norm_smul, Real.norm_of_nonneg (m.step_pos _).le, mul_comm]

abbrev mix (q : Course m n) (s : Drop m) : Course m n where
  seq i := (1 - s.seq i) • p.seq i + s.seq i • q.seq i
  cap := cap_of_tends (((s.tends.const_sub 1).smul p.tends).add (s.tends.smul q.tends))

lemma loc_mix (q : Course m n) (s : Drop m) (i) :
    (p.mix q s).loc i = (1 - s.seq i) • p.loc i + s.seq i • q.loc i := by
  simp only [loc_eq, mix, smul_add]
  rw [smul_comm, smul_comm (m.step i) (s.seq i)]

lemma lim_mix (q : Course m n) (s : Drop m) :
    (p.mix q s).lim = (1 - s.lim) • p.lim + s.lim • q.lim :=
  eq_lim _ (((s.tends.const_sub 1).smul p.tends).add (s.tends.smul q.tends))

end Course
end

abbrev axes (X : Safe m) (n : ℕ) : Safe m := Safe.mkOf m (fun i => Fin n → X i)

abbrev pennant (X : Safe m) (g : ∀ i, AddCommGroup (X i)) (b t : Drop m) : Track X :=
  Track.signed X g b.seq t.seq b.cap t.cap

namespace Track

variable (X) (g : ∀ i, AddCommGroup (X i))

def board : {n : ℕ} → Course m n → Track (axes X n)
  | 0, _ => curtainAt _ 0 0
  | 1, p => (pennant X g (p.b 0) (p.t 0)).relabel (fun _ => (only_axis _).symm)
  | _+2, p => ((pennant X g (p.b 0) (p.t 0)).prod (board p.tail)).relabel
      (fun _ => (split_axis _).symm)

lemma tile_board (p : Course m n) (i) :
    (board X g p).tile i = panes (g i) (p.loc i) := by
  induction n with
  | zero => simp [board, curtainAt, curtain, panes]
  | succ n ih =>
    cases n with
    | zero => rw [board, panes]; rfl
    | succ n =>
      rw [board, panes]
      simp only [relabel, prod, ih]
      rfl

end Track

-- To ease inference, include the row parameters explicitly.
structure Deck (X Y : Safe m) (n : ℕ) where
  g : ∀ i, AddCommGroup (X i)
  k : ∀ i, AddCommGroup (Y i)
  c : ∀ i, Chart (g i) (k i) n
  clear : ∀ i, (c i).Clear

namespace Deck

variable (d : Deck X Y n)

/-- Any choice of plans along the course. -/
structure Pick (p : Course m n) where
  plan : ∀ i, Plan (d.g i) (d.k i) n
  fits : ∀ i, (d.c i).Fits (p.seq i) (plan i)

def pick (p : Course m n) : d.Pick p where
  plan i := (d.clear i (p.seq i)).choose
  fits i := (d.clear i (p.seq i)).choose_spec

namespace Pick
variable {d} {p : Course m n} (e : d.Pick p)

abbrev axis (i) : (Fin n → X i) ≃ Y i :=
  letI := d.g i
  letI := d.k i
  (e.plan i).E.toEquiv.symm

abbrev track : Track Y :=
  (Track.board X d.g (p.pos e.plan)).relabel e.axis

lemma tile_track (i) : e.track.tile i = (e.plan i).tile (p.loc i) := by
  simp only [track, Track.relabel, Track.tile_board]
  rfl

lemma fits_loc (i) : (d.c i).Fits (p.loc i) (e.plan i) :=
  ⟨fun j y h => (e.fits i).low j y (fun k hk => h k
      (mul_le_mul_of_nonneg_right hk (m.step_pos i).le)),
    fun j y h => (e.fits i).high j y (fun k hk => h k
      (mul_le_mul_of_nonneg_right hk (m.step_pos i).le))⟩

end Pick

abbrev play (p : Course m n) : Track Y := (d.pick p).track

end Deck
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
