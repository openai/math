module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Capital

/-!
# A representative of an ordinary vanishing cut

We will use this representative with scores for which the voucher criterion
certifies the wage; or with opals at strict tests, when we have a yearwise
formula. This lets us avoid a fresh choice of representative in a step of
specialization. Here: criterion on a sequence; and comparison in the simplest
case of enlarging the inventory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Willet

open Supply PIT KH Filter
open scoped Ac _root_.Topology
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {W : WireSys B.N} {g : Foundry B S}
  (x : Tailor W) (v : x.a.View) (s : g.Shop)
  (r : (B.script S W).Record) (A : Tokens)

abbrev Cut := Sb ((x.a.eye v).eval (((x.actor s).gear r).v (deg A)))

abbrev rep (K : ∀ w, B.Cuts S W w) : Cut x v s r A :=
  (changeBill x v s r A).push (voucher x v g _ (K (word r A)))

private lemma near {C : Ac.{0}} [Abel C] [Measured C]
    {X Y : C} (f : Mor X Y) (p : Sb X) (u : Sb Y) :
    rdist (f.pull (f.push p)) p ≤ rdist (f.pull u) p := by
  rw [Mor.pull_push, sup_comm, rdist_comm, rdist_of_le le_sup_right, ← gap_eq]
  exact (gap_mono_left (f.ker_le_pull u) p).trans (gap_le_rdist ..)

variable {I : Type}

section
variable (views : I → x.a.View) (m : I → (B.script S W).Record)
    (test : I → Tokens) (K : I → ∀ w, B.Cuts S W w)
    (L : Filter I) (scale : I → ℝ)

/-- Pinning test at this word. -/
abbrev Pinned (b : ∀ i, Cut x (views i) s (m i) (test i)) :=
  Tendsto (fun i => rdist
    ((changeBill x (views i) s (m i) (test i)).pull (b i))
    (voucher x (views i) g _ (K i (word (m i) (test i)))) / scale i) L (𝓝 0)

variable {x s views m test K L scale}

/-- If any candidate passes the pinning test for these scores, so does
the representative. -/
lemma pinned_rep (pos : ∀ i, 0 < scale i)
    {b} (h : Pinned x s views m test K L scale b) :
    Pinned x s views m test K L scale
      (fun i => rep x (views i) s (m i) (test i) (K i)) := by
  apply squeeze_zero _ _ h
  · exact fun i => div_nonneg (rdist_nonneg ..) (pos i).le
  · exact fun i => div_le_div_of_nonneg_right (near ..) (pos i).le

end

private lemma heq_of_push {C : Ac.{0}} [Abel C] {X X' Y Y' : C}
    {f : Mor X Y} {f' : Mor X' Y'} (h : ArrowEq f f')
    {p : Sb X} {p' : Sb X'} (e : HEq p p') : HEq (f.push p) (f'.push p') := by
  cases h
  rw [eq_of_heq e]

variable {x v s r A}

/-- Literal agreement at an enlargement with bill agreement. The equality
of graded objects is already part of `ArrowEq`. -/
lemma rep_agrees {t : (B.script S W).Record}
    (trays : r.tray ⊆ t.tray) (n : t.tray.Names)
    (a : A ⊆ r.tray.kit.tokens)
    (h : ArrowEq (changeBill x v s r A) (changeBill x v s t A))
    (K : ∀ w, B.Cuts S W w) : HEq (rep x v s r A K) (rep x v s t A K) := by
  apply heq_of_push h
  have e : word r A = word t A := Tray.currencyWord_eq n trays a
  rw [e]

end OAI.NumberTheory.Langlands.LatticeModifications.Willet
