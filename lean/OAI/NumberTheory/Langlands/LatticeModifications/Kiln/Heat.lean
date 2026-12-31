module

public import OAI.NumberTheory.Langlands.LatticeModifications.KilnCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Yield

/-!
# Closing the rentals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open Supply Vacuum Dust
open Filter Topology
open scoped Ac
open Mirror

variable {A : Gear} {m : Mill A.N Badge} {S : Finset Badges}

private abbrev Double (m : Mill A.N Badge) (S : Finset Badges) :=
  fun j : S => m.double j

private def Lights {B Z} (r : Rail A.g (m.b.v B)) (b : Screen A.g (m.b.v Z))
    (k : ℕ) (e : ℝ) (j : S) (z : Spigot (m.double j)) :=
  ∀ {x : ∀ j : S, Spigot (m.double j)} {n : Mixer (Double m S)},
    n.Runs A.c.rank x → x j = z →
      Low r b k ((stick m B Z j false).eval n) e ∧
      High r b k ((stick m B Z j true).eval n) e

private lemma light {B Z} {r : Rail A.g (m.b.v B)} {b : Screen A.g (m.b.v Z)}
    {k e} {j : S}
    (h : Moves A.g r b k (m.b.mul B j Z) e) :
    ∃ z : Spigot (m.double j), A.c.rank z.carrier = 1 ∧ Lights r b k e j z := by
  obtain ⟨z,hz,lo,hi⟩ := h.pair
  refine ⟨z,hz,?_⟩
  rintro x n hn rfl
  simp only [stick, BTrace.eval]
  exact ⟨lo.cross (A.c.same_mixer hn j _), hi.cross (A.c.same_mixer hn j _)⟩

variable [BoardKit] {F : Badges} {P : Curve} {c : Cell Badge} {a g u h δ : ℝ}

lemma Ice.heat {H : A.c.Cut (m.b.v c.A)}
    (ice : Ice A.g m.b P c a g u h δ H)
    (gold : m.Gold A F) (sub : c.G ⊆ F.powerset)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hh : 0 ≤ h) (hw : h ≤ A.g.W) (hu : 0 ≤ u) :
    h*u*yieldRate c.G δ (bits c.G * P a - P (a - c.G.card*g)) ≤
      A.c.cost (clog m A.c c (A.c.wr H (m.car c.G))) (m.cell c).d (A.g.floor h _) := by
  obtain ⟨s,t,hs,ht,hst,r,hr,hr',w⟩ := ice
  choose b roll move using fun j : c.G => w j.val j.prop
  choose x hx lx using fun j : c.G => light (j := j) (move j)
  have hn := BoardKit.make_runs A.c.isRank A.c.unit_rank hx
  let idx (i : Pair c.G) : c.G := ⟨i.j,i.mates.mem⟩
  let dummy (_ : Pair c.G) : Band A.g (m.b.v c.A) := ⟨⊥,⊥,le_rfl⟩
  have test : ((iceFork m c).rack (.make x)).Tested r dummy
      (fun i => b (idx i)) (δ*(t*u)) := by
    refine ⟨fun i => (lx _ hn rfl).1, fun i => (lx _ hn rfl).2, fun i => ?_⟩
    simp only [iceFork, Fork.rack, BTrace.eval]
    exact side_zero rfl (by positivity)
  have dn (i) : t*u*(0-δ) ≤ (dummy i).span := by
    simpa [dummy, Band.span] using mul_nonneg (mul_nonneg ht.le hu) hd
  apply le_trans _ (iceFork_le A.g m c H h)
  simpa using (valid_iceFork m c).heat gold sub hn test hr hr' dn
    (fun i => roll _) hs ht hst hd hd' hh hw hu

omit [BoardKit] in
lemma patchErase {α : Type} [DecidableEq α] {S : Finset α} (y : S)
    {U : α → Type} {p : ∀ j, U j → Prop}
    (u : U y.val) (hu : p _ u)
    (v : ∀ j : (S.erase y.val), U j.val) (hv : ∀ j, p _ (v j)) :
    ∃ x : ∀ j : S, U j.val, (∀ j, p _ (x j)) ∧ x y = u ∧
      ∀ j : (S.erase y.val), x ⟨_, Finset.mem_of_mem_erase j.prop⟩ = v j := by
  have sub (j : S) (h : y ≠ j) : j.val ∈ S.erase y.val :=
    Finset.mem_erase.mpr ⟨fun w => h (Subtype.ext w.symm),j.prop⟩
  refine ⟨fun j => if h : y = j then h ▸ u else v ⟨_,sub j h⟩, fun j => ?_, ?_, fun j => ?_⟩
  all_goals beta_reduce
  · split
    · subst j; exact hu
    · rename_i h; exact hv ⟨_,sub j h⟩
  · rw [dite_eq_left rfl]
  · have k : y ≠ ⟨_, Finset.mem_of_mem_erase j.prop⟩ :=
      fun h => (Finset.mem_erase.mp j.prop).1 (congrArg Subtype.val h.symm)
    rw [dite_eq_right k]

/-- Score sought, in rate units, for the derivative stack. -/
def coalScore (P : Curve) (J : Finset Badges) (a g : ℝ) :=
  bits J*(P (a+g) - P a) -
    (P (a+g - J.card*g) - P (a - J.card*g)) + pairs J*P (a+g)

lemma Coal.heat {y : c.G}
    (coal : Coal A.g m.b P c y a g u δ)
    (gold : m.Gold A F) (sub : c.G ⊆ F.powerset)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hu : 0 ≤ u) :
    A.c.W*u*yieldRate (c.G.erase y.val) δ (coalScore P (c.G.erase y.val) a g) ≤
      A.c.cost ⊤ (m.stack c.A c.G (c.G.erase y.val) y.val) ⊥ := by
  obtain ⟨s,t,hs,ht,hst,r,w,hr,hr',hw,corner⟩ := coal
  let J := c.G.erase y.val
  choose b d roll move wide side using fun j : J => corner j.val j.prop
  let inc (j : J) : c.G := ⟨_, Finset.mem_of_mem_erase j.prop⟩
  choose v hv lv using fun j : J => light (j := inc j) (move j)
  obtain ⟨z,hz,lz⟩ := A.c.exists_pair w w hw hw
  obtain ⟨x,hx,xy,xj⟩ :=
    patchErase (p := fun j (i : Spigot (m.double j)) => A.c.rank i.carrier = 1)
      y z hz v hv
  have hn := BoardKit.make_runs A.c.isRank A.c.unit_rank hx
  let idx (i : Pair J) : J := ⟨_,i.mates.mem⟩
  have test : ((coalFork m c y).rack (.make x)).Tested r (fun i => d (idx i))
      (fun i => b (idx i)) (δ*(t*u)) := by
    refine ⟨fun i => (lv _ hn (xj (idx i))).1, fun i => (lv _ hn (xj (idx i))).2, fun i => ?_⟩
    apply (side (idx i)).cross
    simp only [coalFork, Fork.rack, stick, BTrace.eval]
    subst z
    exact (lz _).1.trans (A.c.same_mixer hn y _)
  apply le_trans _ (coalFork_le A.g m c y)
  refine (valid_coalFork m c y).heat gold sub hn test hr ?_ (fun i => wide _)
    (fun i => roll _) hs ht hst hd hd' A.c.pos.le le_rfl hu
  rw [Band.spanUnder, inf_top_eq, sup_eq_left.mpr (r.lastBand _).le, sub_sub_eq_add_sub,
    add_sub_right_comm]
  exact hr'

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
