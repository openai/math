module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Cue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Combo

/-!
# Approximately playing songs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open _root_.Topology
open Filter hiding map_top map_bot map_inf map_sup

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

def tol (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma tol_pos (n) : 0 < tol n := by unfold tol; positivity

lemma tol_anti : Antitone tol := by
  intro a b le
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma tol_tendsto : Tendsto tol late (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left UFrame.omega_le_atTop

lemma tol_small {ε : ℝ} (h : 0 < ε) : ∃ n, tol n < ε :=
  (tol_tendsto.eventually (gt_mem_nhds h)).exists

structure Draft (s : Song Q) (D : W.Kiosk) where
  cut : Set s.A → D.S.Single

namespace Draft

variable {s : Song Q} {D E : W.Kiosk}
  (x : Draft s D)

def mic (p : t.good) (j : ℤ) (C : Set s.A) :=
  D.read p j (x.cut C)

def run (p j) (c : Cue s.A) :=
  c.eval (x.mic p 0) (x.mic p j)

def err (p j) (c : Check s.A) :=
  dist (x.run p j c.left) (x.run p j c.right)

/-- Test through pitch range n. -/
def Fits (n : ℕ) : Prop :=
  ∀ (p : t.good) (j : ℤ), j ∈ Set.Icc (-(n:ℤ)) n →
    ∀ c, s.request p j c → x.err p j c ≤ tol n

lemma Fits.mono {x : Draft s D} {m n} (h : x.Fits n) (le : m ≤ n) : x.Fits m :=
  fun p j hj c w =>
    (h p j ⟨by obtain ⟨l,r⟩ := hj; omega, by obtain ⟨l,r⟩ := hj; omega⟩ c w).trans (tol_anti le)

def push (E : W.Kiosk) (u : D.Push E) : Draft s E :=
  ⟨fun b => u.s (x.cut b)⟩

lemma err_push (E : W.Kiosk) (u : D.Push E) (p j c) :
    (x.push E u).err p j c = x.err p j c := by
  let f := pb (u.w p)
  have e (r) : f (x.run p j r) = (x.push E u).run p j r :=
    Cue.map f.toBoundedLatticeHom (fun _ => u.w_read p 0 _) (fun _ => u.w_read p j _) _
  rw [err,← e,← e]
  exact f.rdist_eq _ _

lemma Fits.push {x : Draft s D} {n} (h : x.Fits n) (E : W.Kiosk) (u : D.Push E) :
    (x.push E u).Fits n := by
  intro p j hj c w
  rw [err_push]
  exact h p j hj c w

end Draft

namespace Tour

def cells (a : Tour W) {s : Song Q} (x : ∀ i, Draft s (a.d i))
    (b : Set s.A) : a.S :=
  ordinary.see fun i => (x i).cut b

lemma cue (a : Tour W) {s : Song Q} (x : ∀ i, Draft s (a.d i))
    (p : Rolls t) j (c : Cue s.A) :
    ordinary.see (fun i => (x i).run (p i) j c) =
      c.eval (fun b => a.read p 0 (a.cells x b))
        (fun b => a.read p j (a.cells x b)) := by
  induction c with
  | sup d e f g => rw [Cue.eval,← f,← g]; rfl
  | inf d e f g => rw [Cue.eval,← f,← g]; rfl
  | _ => rfl

variable (a : Tour W) {s : Song Q} (x : ∀ i, Draft s (a.d i))

def Reps (y : Label a.S s.A) : Prop := a.cells x = y.cell

lemma errs (h : ∀ i, (x i).Fits i) (p : Rolls t) (j c)
    (w : ∀ᶠ i in late, s.request (p i) j c) :
    Tendsto (fun i => (x i).err (p i) j c) late (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds tol_tendsto (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [w,UFrame.omega_le_atTop (eventually_ge_atTop j.natAbs)] with i v hi
  exact h i _ _ ⟨by omega, by omega⟩ c v

lemma decode (h : ∀ i, (x i).Fits i) :
    ∃ y, a.Track s y ∧ a.Reps x y := by
  let u (p j) b := a.read p j (a.cells x b)
  have tests (p : Rolls t) (j) (c : Check s.A) (w : ∀ᶠ i in late, s.request (p i) j c) :
      c.left.eval (u p 0) (u p j) = c.right.eval (u p 0) (u p j) := by
    unfold u
    rw [← cue,← cue]
    exact Shard.eq_iff.mpr (a.errs x h p j c w)
  obtain ⟨q⟩ := good_prime t
  let p : Rolls t := fun _ => q
  obtain ⟨y,e⟩ := Label.decode (a.cells x) (a.read p 0) (a.read_inj ..)
    (u p 0) (u p 0) (fun _ => rfl)
    (fun c ne => tests _ _ c (Eventually.of_forall fun _ => s.wants _ _ c ne))
  refine ⟨y,⟨?_,?_⟩,(funext e).symm⟩
  · intro p j c b
    simp only [Event.Splits,Label.ev_yes,Label.ev_no,ear,Label.push_cell,e]
    exact tests p j (.split b c) (Eventually.of_forall fun _ => trivial)
  · intro p j d e' ne
    apply Ultrafilter.frequently_iff_eventually.mp
    intro g
    apply ne
    rw [Label.atom,Label.atom,e,e]
    exact tests p j (.meet d e') g

variable {a x} {y : Label a.S s.A}

lemma Track.err_tend (hy : a.Track s y) (e : a.Reps x y)
    (p : Rolls t) j (c : Check s.A)
    (w : ∀ᶠ i in late, s.request (p i) j c) :
    Tendsto (fun i => (x i).err (p i) j c) late (𝓝 0) := by
  apply Shard.eq_iff.mp
  rw [cue,cue,e]
  refine Label.patches (a.ear p 0 y) (a.ear p j y)
    (P:=fun c => ∀ᶠ i in late, s.request (p i) j c) (hy.comm p j) ?_ c w
  intro d e n
  by_contra ne
  obtain ⟨_,g,h⟩ := (n.and (hy.play p j d e ne)).exists
  exact g h

lemma Track.fits (hy : a.Track s y) (e : a.Reps x y) (n) :
    ∀ᶠ i in late, (x i).Fits n := by
  have := good_prime t
  unfold Draft.Fits
  apply UFrame.omega.eventually_forall.mpr
  intro p
  apply (eventually_all_finite (Set.finite_Icc _ _)).mpr
  intro j _
  apply eventually_all.mpr
  intro c
  by_cases w : ∀ᶠ i in late, s.request (p i) j c
  · exact ((hy.err_tend e p j c w).eventually (gt_mem_nhds (tol_pos n))).mono
      fun _ h _ => h.le
  · have z : ∃ᶠ i in late, ¬s.request (p i) j c := not_eventually.mp w
    exact (Ultrafilter.frequently_iff_eventually.mp z).mono fun _ g h => (g h).elim

lemma reps (s : Song Q) (y : Label a.S s.A) :
    ∃ x, a.Reps (s:=s) x y := by
  choose g h using fun b => ordinary.exists_rep (y.cell b)
  exact ⟨fun i => ⟨fun b => g b i⟩,funext h⟩

lemma Reps.atom (e : a.Reps x y) (d) :
    Tendsto (fun i => rk ((x i).cut {d})) late (𝓝 (rk (y.atom d))) := by
  rw [Label.atom,← e]
  exact Shard.mass_tendsto _

end Tour

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
