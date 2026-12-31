module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.RecipePalette
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Paint
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Invariance
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Sensor ports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity Lab

variable {S : Static}

theorem run_resonant {A B D E : Alphabet} (C : Climate S)
    (p : Port A E) (read : Port B A) (noise : Port D A) (t : ℝ) :
    S.run p (resonant C read noise t) = resonant C (read.trans p) (noise.trans p) t := by
  simp only [resonant, Rack.run_add, C.tag_trans]

theorem resonant_mem {A B D : Alphabet} {C : Climate S} (hc : C.Valid)
    (read : Port B A) (noise : Port D A) (t : ℝ) :
    resonant C read noise t ∈ Set.range C.embed := by
  simp only [resonant, hc.tag_eq, ← hc.embed_coneAdd]
  exact Set.mem_range_self _

namespace Recipe

attribute [local implicit_reducible] Stock.core Stock.dry Stock.full

variable {G I : Type} (R : Recipe G I)

section

variable (i : I) (A : Alphabet)

/-- Read a phase and noise pair from an enlarged alphabet using an
offset. -/
def pickup (f : A → R.Phase i) : Port (R.Cell i) (A.prod (R.Cell i)) where
  get t := (t.2.1 + f t.1, t.2.2)
  put t c := (t.1, c.1 - f t.1, c.2)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := rfl

@[simp] theorem get_pickup (f : A → R.Phase i) (t : A.prod (R.Cell i)) :
    (R.pickup i A f).get t = (t.2.1 + f t.1, t.2.2) := rfl

@[simp] theorem put_pickup (f : A → R.Phase i) (t : A.prod (R.Cell i)) (c : R.Cell i) :
    (R.pickup i A f).put t c = (t.1, c.1 - f t.1, c.2) := rfl

@[simp] theorem pickup_zero :
    R.pickup i A (fun _ => 0) = .right _ _ := by
  apply Port.ext; simp

theorem noise_pickup (f : A → R.Phase i) :
    (Port.right _ _).trans (R.pickup i A f) = (Port.right _ _).trans (.right _ _) := by
  apply Port.ext; simp

variable [Finite I]

@[simp] theorem shift_apply (f : A → R.Phase i) (t : A.prod R.stock.Fresh) :
    R.shift i A f t = (t.1, R.addPhase i (f t.1) t.2) := rfl

@[simp] theorem shift_symm_apply (f : A → R.Phase i) (t : A.prod R.stock.Fresh) :
    (R.shift i A f).symm t = (t.1, R.addPhase i (-(f t.1)) t.2) := rfl

theorem put_sock (f : A → R.Phase i) (t : A.prod R.stock.Fresh) (c : R.Cell i) :
    (R.sock i A f).put t c =
      (t.1, (Port.coord R.Cell i).put t.2 (c.1 - f t.1, c.2)) := by
  simp [sock, addPhase, sub_eq_add_neg]

theorem sock_pickup {D : Alphabet} (p : Port D A) (f : D → R.Phase i) :
    R.sock i A (fun a => f (p.get a)) =
      (R.pickup i D f).trans (p.prod (.coord R.Cell i)) := by
  apply Port.ext
  simp [put_sock]

theorem shift_sock (f g : A → R.Phase i) :
    (R.sock i A g).trans (R.shift i A f).symm.port =
      R.sock i A (fun a => f a + g a) := by
  have eqn : (R.shift i A g).symm.trans (R.shift i A f).symm =
      (R.shift i A fun a => f a + g a).symm := by
    apply Gate.ext; simp [addPhase_addPhase]
  rw [sock, Port.trans_assoc, ← Port.port_trans, eqn]
  rfl

end

/-- Sensor on a single cell. -/
def ringlet (C : Climate S) (i : I) : S.Flag (R.Cell i) :=
  resonant C (R.sense i) (.right _ _) R.theta

variable [Finite I]

theorem noise_listen (i : I) (h : G) :
    (Port.right _ _).trans (R.listen i h) = R.noise i := by
  apply Port.ext
  simp [listen, put_sock, noise, hole]

theorem palette_y_eq (C : Climate S) (i : I) (h : G) :
    (R.palette C).y i h = S.run (R.listen i h) (R.ringlet C i) := by
  rw [ringlet, run_resonant, noise_listen]; rfl

theorem palette_z_eq (C : Climate S) (i : I) :
    (R.palette C).z i = S.run (R.play i) (R.ringlet C i) := rfl

theorem palette_y_law (C : Climate S) (i : I) (h : G) :
    ((R.palette C).y i h).law = ((R.palette C).z i).law := by
  rw [palette_y_eq, palette_z_eq, Rack.law_run, Rack.law_run]

theorem palette_x_k {C : Climate S} (hc : C.Valid) (ht : 0 ≤ R.theta) (g : G) :
    ApartShown₂ (S := S) ((R.palette C).x g) ((R.palette C).k g) (R.palette C).k' :=
  ⟨_, _, _, _, (R.lock_word g).symm, ⟨_, rfl⟩, ⟨_, (C.tag_trans _ _ _).symm⟩,
    ⟨_, (R.pin_lock hc g ht).symm⟩⟩

theorem palette_y_k {C : Climate S} (hc : C.Valid) (ht : 0 ≤ R.theta)
    (i : I) (h g : G) :
    ApartShown₂ (S := S) ((R.palette C).y i h)
      (S.run R.stock.corePort ((R.palette C).k g))
      (S.run R.stock.corePort (R.palette C).k') := by
  rw [palette_y_eq]
  let sh := (R.shift i R.stock.core (fun a => R.mix i (R.M h a.1))).symm.port
  let p := R.stock.corePort.trans sh
  have eqn {B : Alphabet} (q : Port B R.stock.core) :
      S.run p (C.tag q R.theta) = S.run R.stock.corePort (C.tag q R.theta) := by
    rw [← C.tag_trans, ← C.tag_trans]
    exact hc.tag_eq_hot ht (fun _ _ => Iff.rfl)
  exact ⟨_, _, R.listen i h, p,
    ((Port.apart _ _).symm.pre_left (.coord _ _)).post sh,
    ⟨_, rfl⟩, ⟨_, eqn (R.rod g)⟩, ⟨_, eqn R.pin⟩⟩

/-- Contribution sought from the hidden word. -/
def voice (i : I) (g h : G) (v : R.V) : R.Phase i :=
  R.mix i (R.M h ((R.M g).symm (R.b v)))

/-- Sensor movement by a phase perturbation. -/
def movement (C : Climate S) (i : I) {A : Alphabet} (e : A → R.Phase i) : ℝ :=
  dist (S.run (R.pickup i A e) (R.ringlet C i))
    (S.run (.right A _) (R.ringlet C i))

theorem y_cost (C : Climate S) (i : I) (g h : G) (r : R.V → R.Phase i) :
    dist ((R.palette C).y i h)
      (S.run (R.sock i R.stock.core (fun a => R.nuisance i g h a + r a.2.2))
        (R.ringlet C i)) =
    R.movement C i (A := R.V) (fun v => R.voice i g h v - r v) := by
  let f (a : R.stock.core) := R.nuisance i g h a + r a.2.2
  let e (v : R.V) := R.voice i g h v - r v
  let sh := (R.shift i R.stock.core f).symm.port
  have hi : (R.sock i _ (fun a => e ((R.word g).get a))).trans sh = R.listen i h := by
    rw [shift_sock, listen]
    congr 1
    funext a
    dsimp only [f, nuisance, e, voice]
    rw [get_word, map_sub (R.M h), map_sub (R.mix i)]
    abel
  have hj : (R.sock i _ (fun _ => 0)).trans sh = R.sock i _ f := by
    rw [shift_sock]; simp

  rw [palette_y_eq, ← hi, ← hj, Rack.run_trans, Rack.run_trans, Rack.dist_run,
    sock_pickup, R.sock_pickup i _ (R.word g) (fun _ => 0), Rack.run_trans, Rack.run_trans,
    Rack.dist_run, pickup_zero]
  rfl

theorem palette_matches {C : Climate S} {i : I} {g h : G} {ε : ℝ}
    (hle : R.movement C i (A := R.V) (fun v => R.voice i g h v - R.msg i v) ≤ ε) :
    (R.palette C).Matches i g h ε := by
  have hp : (R.play i).trans R.stock.dryPort =
      R.sock i R.stock.core (fun a => R.msg i a.2.2) := by
    apply Port.ext
    simp [play, Stock.dryPort, put_sock]
  unfold Palette.Matches
  rw [palette_z_eq]
  change dist _ (S.run (R.hook i g h).port (S.run R.stock.dryPort _)) ≤ _
  rw [← Rack.run_trans _ (R.play i), hp, ← Rack.run_trans, hook, shift_sock,
    R.y_cost C i g h (R.msg i)]
  exact hle

theorem palette_misses {C : Climate S} {i : I} {g h : G} {ε : ℝ}
    (hle : R.movement C i (A := R.V) (R.voice i g h) ≤ ε) :
    (R.palette C).Misses i g h ε := by
  let d := R.sock i R.stock.core (R.nuisance i g h)
  refine ⟨S.run d (R.ringlet C i), ?_, ?_, ?_⟩
  · have eqn := R.y_cost C i g h (fun _ => 0)
    simp only [add_zero, sub_zero] at eqn
    exact eqn.le.trans hle
  · rw [palette_y_eq, Rack.law_run, Rack.law_run]
  · refine ⟨_, _, (R.word g).trans R.stock.corePort, d, ?_,
      ⟨C.thermal _ (-R.theta), ?_⟩, ⟨_, rfl⟩⟩
    · intro a v c
      simp [d, put_sock, Stock.corePort, nuisance_lock, (R.lock_word g).get]
    · rw [Rack.run_trans]
      rfl

end Recipe
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
