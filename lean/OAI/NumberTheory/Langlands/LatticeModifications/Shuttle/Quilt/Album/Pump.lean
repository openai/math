module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Vac
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Stub

/-!
# Making vacuum shots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

namespace Album
variable (a : Album U v) {p q x y : Post M}

variable [GenerationAPI]

abbrev shot (f : Link v x y) : Family a.Hearts (LampYear v) :=
  fun i => ⟨_,_,a.hit f i⟩

lemma vac (h : a.Staked x) (k : a.Staked y) (f : Link v x y) :
    Vac U (a.base x) (a.shot f) where
  paid := a.paid_base h
  src := .of_forall fun _ => ⟨lens_exact .., fun _ => lens_len ..⟩
  paidDst := a.paid k

lemma shot_good (h : a.Staked x) (k : a.Staked y) {f : Link v x y}
    (t : a.Tack f) {p}
    (w : Tendsto (fun i => bill ((f.wl p i).eval)) U.f (𝓝 0)) :
    Good U (a.shot f) (a.page p).val := by
  intro ε e
  filter_upwards [w.eventually (ge_mem_nhds e),h.funded,k.funded,t] with i b c d z
  exact (bill_conj (slide_spec (t := a.t i) c d z (p i))).le.trans b

/-- Can clear every stock with a single shot, assuming the target eventually
is source times a coupon up to passive packet permutation. -/
lemma pump (h : a.Staked x) (k : a.Staked y) {b r} (u : Stub U v b r)
    (g : ∀ᶠ i in U.f, Disjoint ((M.bench i).S.act (a.move i) ⊤) (r i))
    (w : ∀ᶠ i in U.f, Nonempty (PktPerm (x.mul b i) (y i))) :
    ∃ s, Vac U (a.base x) s ∧ dst s = a.look y ∧
      ∀ p : Post M, u.Pays (p.mul x) → Good U s (a.page p).val := by
  classical
  let z : Link v (x.mul b) y := fun i =>
    if e : Nonempty (PktPerm (x.mul b i) (y i)) then e.some.hom _ _ else 0
  let f : Link v x y := fun i => (u.add x i).seq (z i)
  have t : a.Tack f := by
    filter_upwards [w,g,u.bank_add x] with i e c d
    have l : z i = e.some.hom _ _ := dite_eq_left e
    unfold f
    rw [l]
    intro _ _ j; exact slides c (d.seq (banked_perm e.some)) j
  refine ⟨_,a.vac h k f,rfl, fun p paid =>
    a.shot_good h k t ((u.add_wl x p paid).congr' ?_)⟩
  filter_upwards [w] with i e
  have l : z i = e.some.hom _ _ := dite_eq_left e
  dsimp only [Link.wl,f]
  rw [l,Mat.wl_seq]
  exact (((Twirl.perm _ _ e.some).wl (p i)).post _).symm

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
