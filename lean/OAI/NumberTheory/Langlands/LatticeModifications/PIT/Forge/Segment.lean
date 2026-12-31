module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Ceiling

/-!
# Annual criterion for pressing slices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Cube Filter Stamping
open scoped Ac
namespace Forge

variable {I D : Type} {M : Machine I} [AddCommGroup D] {i : I}

section
variable (p : Forge M) (s : Station I) (E : I → Tokens) (k : I → ℕ)

abbrev Rails := Fin (p.n+1)

/-- Annual slice proof for one mode. -/
def Play (t : ℚ) (q : Hop M i (p.n+1)) (Y : p.Rails → Tokens)
    (d : p.net.mode i) (f : ∀ j, Mor q.ped ((M.R i).v (deg (Y j)) ⊗ₒ q.ped)) : Prop :=
  let x : Turns (M.R i) Y := ⟨q.ped, f⟩
  (∀ a b (e : Edge a b), ∃ h : deg (Y e.step.choose) = q.gain b - q.gain a,
    ∀ l, p.net.select i l = d → q.act l e.le =
      (Car.mk ((M.bench i).F.map (f e.step.choose ≫ₐ (tBraid ..).hom))).regrade h) ∧
  Pressed (fun _ A v => ∃ e, p.Atom s E k i e A v) (fun _ => count (k i) t) x ∧
  ∃ v, x.Runs (M.bench i).rank v ∧ ∀ j, (p.Atom s E k i d).Wreath (count (k i) t) _ (v j)

end

variable {p : Forge M} {s : Station I} {θ : ℚ →+ Entry I D}
variable {E E' : I → Tokens} {k k' : I → ℕ} {t : ℚ} {q : Motion M (p.n+1)}

theorem slice_of_play (Y : p.Rails → I → Tokens)
    (radii : Radii s q (θ t) Y) (rank : RankOne M s.U (ped q))
    (usage : Usage s.U s.K s.F (openLane I) (full Y))
    (play : ∀ᶠ i in s.U.f, ∀ d, ∃ f, p.Play s E k t (q i) (fun j => Y j i) d f) :
    p.Slice s E k θ t q := by
  refine ⟨Y,radii,⟨radii.nonneg,radii.approaches,radii.disj,radii.pay,rank,usage⟩,fun d => ?_⟩
  let Good i := ∃ f, p.Play s E k t (q i) (fun j => Y j i) (d i) f
  classical
  let f (i) := if g : Good i then g.choose else 0
  have h : ∀ᶠ i in s.U.f, p.Play s E k t (q i) (fun j => Y j i) (d i) (f i) := by
    filter_upwards [play] with i v
    rw [show f i = (v (d i)).choose from dite_eq_left (v (d i))]
    exact (v _).choose_spec
  let col (j) : StepOp (Y j) (ped q) := fun i => f i j
  refine ⟨col, ?_, h.mono fun _ x => x.2.1, h.mono fun _ x => x.2.2⟩
  filter_upwards [h] with i g
  intro a b e
  obtain ⟨e,r⟩ := g.1 a b e
  refine ⟨e,fun l hl => ?_⟩
  rw [r l hl, AF.map_seq]
  rfl


lemma atom_eq (e : E i = E' i) (m : k i = k' i) :
    p.Atom s E k i = p.Atom s E' k' i := by
  funext d; unfold Atom; rw [e,m]

theorem Slice.congr (h : p.Slice s E k θ t q)
    (e : E =ᶠ[s.U.f] E') (m : k =ᶠ[s.U.f] k') : p.Slice s E' k' θ t q := by
  obtain ⟨Y,r,set,h⟩ := h
  refine ⟨Y,r,set,fun d => ?_⟩
  obtain ⟨f,a,b,c⟩ := h d
  refine ⟨f,a,?_,?_⟩
  · filter_upwards [b,e,m] with i v x y
    rwa [← atom_eq x y, ← y]
  · filter_upwards [c,e,m] with i v x y
    rwa [← atom_eq x y, ← y]

theorem Promises.congr {goal} (h : p.Promises θ s goal E k)
    (e : E =ᶠ[s.U.f] E') (m : k =ᶠ[s.U.f] k') : p.Promises θ s goal E' k' :=
  fun t ht q sl => h t ht q (sl.congr e.symm m.symm)

end Forge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
