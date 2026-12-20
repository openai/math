/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Exact

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

/-- Flags close through nominal precision, in a common cap. -/
structure Copy (c : ℝˢ) (X Y : S.V.Flag) : Prop where
  box : X.box c
  box' : Y.box c
  dist : X.d₁ Y / S.V.dim ≺ₐ[R.B] 1

variable {R} {c : ℝˢ}

theorem Cap.mod0 (p : R.Cap c) : C.G.Mod c := by trop only [p.2,R.below]

namespace Copy
variable {X Y Z W : S.V.Flag}

theorem refl (x : X.box c) : R.Copy c X X := ⟨x,x,by simp; trop -triggers⟩
theorem symm (h : R.Copy c X Y) : R.Copy c Y X :=
  ⟨h.box',h.box,by rw [Flag.d₁_comm]; exact h.dist⟩
theorem move (h : R.Copy c X Y) (g : S.V.Aut) : R.Copy c (g.move X) (g.move Y) :=
  ⟨Flag.Within.move _ h.box,Flag.Within.move _ h.box',by rw [Iso.d₁_move]; exact h.dist⟩

theorem first (h : R.Copy c X Y) (z : Z.box c) (p : R.Cap c) :
    Duplex R.B (dot X Z) (dot Y Z) where
  approx := by
    unfold dot
    rw [AlmostEq,← sub_div]
    rtrop only [h.dist,z.pair_lip X Y p.mod0,p.2]
  right := by rtrop only [dot_bound h.box' z p.1 p.mod0,p.2]

theorem pair (h : R.Copy c X Y) (k : R.Copy c Z W) (p : R.Cap c) :
    Duplex R.B (dot X Z) (dot Y W) := by
  refine (h.first k.box p).trans ?_
  rw [dot_comm,dot_comm Y]; exact k.first h.box' p

theorem sq (h : R.Copy c X Y) (k : R.Copy c Z W) (p : R.Cap c) :
    Duplex R.B (sqDist X Z) (sqDist Y W) :=
  ((h.pair h p).add (k.pair k p)).sub
    (Duplex.mul (.refl (by trop -triggers)) (h.pair k p))

end Copy

namespace Stock

private theorem exchange {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {b m n m' n' h e f f' g g' k : K} (paid : m'*h+n'*e+f'-g' ≤ₐ[b] k)
    (heavy : 0 ≤ m' ∧ 1 ≼ₐ[b] m') (unit : 0 ≤ n' ∧ 1 ≼ₐ[b] n')
    (h0 : 0 ≤ h) (e0 : 0 ≤ e) (budget : k ≼ₐ[b] 1)
    (m1 : Duplex b m m') (n1 : Duplex b n n')
    (f1 : Duplex b f f') (g1 : Duplex b g g') :
    m*h+n*e+f-g ≤ₐ[b] k := by
  have cap : h ≼ₐ[b] 1 ∧ e ≼ₐ[b] 1 := by trop -triggers [f1.right,g1.right]
  exact ((((m1.mul (.refl cap.1)).add (n1.mul (.refl cap.2))).add f1).sub g1).approx.le.trans paid

variable {I : Type} [Fintype I] {x : C.Loop} {u : C.Line}
  {z : I → Ink} {w r : I → C.G.R} {t : I → I → C.G.R} {m n : C.G.R}
  {F Y P : I → S.V.Flag} (h : R.Stock z w r t m n)

include h
theorem winner (a : C.Works u) (cap : R.Cap c)
    (copy : ∀ i, R.Copy c (F i) (Y i)) (pay : ∀ i, R.Ready x (P i))
    (move : ∀ i, (flash S x (z i)).move ((C.play S.s u).move (Y i)) = P i) :
    ∃ X e, R.Receipt x w r t m n c u F P X e := by
  obtain ⟨X,e,D⟩ := h.literal a cap (fun i => (copy i).box') pay move
  refine ⟨X,e,D.box,D.blue,?_,?_⟩
  · refine exchange D.main h.heavy h.paid (S.height_nn _) (R.energy_nn ..) ?_ h.dm h.dn ?_ ?_
    · exact mod_total fun i => ((h.dw i).mul (.refl (pay i).height)).left
    · exact .sum fun i =>
        (((h.dw i).mul ((h.dm.mul (h.dr i)).add h.dn)).mul
          (Copy.sq (.refl D.box) (copy i) cap)).half
    · exact .sum fun i => .sum fun j =>
        ((((h.dw i).mul (h.dw j)).mul (h.dt i j)).mul
          ((copy i).sq (copy j) cap)).quarter
  · intro Z b
    have k {W : S.V.Flag} (l : W.box c) :=
      (Duplex.sum fun i => (((h.dw i).mul (h.dr i)).mul (Copy.sq (.refl l) (copy i) cap)).half).approx
    exact (AlmostLE.add (.refl _) (k D.box).le).trans
      ((D.prox Z b).trans (.add (.refl _) (k b).symm.le))

end Stock

variable (R)

/-- One-axis flag BG, for standard finite charge arrays.
See also `Rotor.brokers` for the other direction. -/
theorem bg : R.BG := by
  intro I _ x u c z w r t m n F P a cap T places
  let g := C.play S.s u
  let f i := flash S x (z i)
  apply Stock.winner (Y:=fun i => g.symm.move ((f i).symm.move (P i)))
    (z:=z) ⟨T,fun i => (places i).mark⟩ a cap _ (fun i => (places i).ready)
  · intros; simp [g,f]
  intro i
  have p := places i
  have k : R.Copy c (P i) ((f i).move (g.move (F i))) :=
    ⟨p.paid,Flag.Within.move _ (Flag.Within.move _ p.box),p.near⟩
  simpa using (k.symm.move (f i).symm).move g.symm
