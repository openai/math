module

public import OAI.NumberTheory.Langlands.Hyper.Family.Packets
public import OAI.NumberTheory.Langlands.Hyper.HyperSplit

/-!
# Split injections for families of probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {L : Type} [AddCommGroup L] [Module k L]
  {Q F : Type} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  (P : Family k Q F L) (T : Trial k C L)
  {J : GrothendieckTopology C}
  {B : Type} [Ring B] [Algebra k B] {a : DGA k B} (r : Attach a P.gr)

namespace Family

/-- Column disjointness, tested coordinatewise (no stalk of infinite products needed). -/
def perp {D : Columns J} (M : Perp D T.M) : Perp D (P.sys T) where
  rel i x y := ∀ f, M.rel i (P.valF T x f) (P.valF T y f)
  zero _ _ f := by simp [M.zero]
  symm h f := M.symm (h f)
  add h k f := by rw [map_add,LinearMap.add_apply]; exact M.add (h f) (k f)
  smul c h f := by rw [map_smul,LinearMap.smul_apply]; exact M.smul c (h f)
  refine h _ _ := forall_congr' fun _ => M.refine h _ _
  disjoint h k d _ _ _ := M.disjoint h k d _ _

variable [CharZero k]

/-- Generator system. -/
abbrev gens : Generators k C where
  toSys := P.sys T
  gr := P.packetGr T
  degree := P.res_degree T

/-- Extension directed by the label differential. -/
abbrev ext : Labelled C r where
  gen := P.gens T
  q _ := P.label T
  degree := P.label_degree T
  natural _ _ := rfl

abbrev kernel (W : Submodule k L) : (P.ext T r).Kernel where
  K := P.ker W
  stable := P.ker_stable W

variable {T} {W : Submodule k L}

lemma detected (h : T.Detected J W) : (P.kernel T r W).Detected J :=
  let ⟨D,M,h⟩ := h
  ⟨D,P.perp T M,fun i x hx f => by
    change P.b (P.label T x) f ∈ W
    rw [← P.lift]
    exact h _ _ (hx f)⟩

omit [CharZero k] in
def atKer : P.ker W →ₗ[k] F →ₗ[k] W where
  toFun x := (P.b x.val).codRestrict W x.prop
  map_add' x y := LinearMap.ext fun f =>
    Subtype.ext (LinearMap.congr_fun (P.b.map_add x.val y.val) f)
  map_smul' c x := LinearMap.ext fun f =>
    Subtype.ext (LinearMap.congr_fun (P.b.map_smul c x.val) f)

variable (s : T.Solve W)

lemma limited_atKer (x : P.ker W) : P.args.Limited (P.atKer x) :=
  (P.limited_b x.val).imp fun _ h _ hi _ hx => Subtype.ext (h _ hi _ hx)

/-- Lift packet for label of weight zero. -/
def solve (X) : P.ker W →ₗ[k] P.packets T X :=
  P.build T (P.ker W).subtype (P.atKer.compr₂ (s.y X))
    (fun x => (P.limited_atKer x).post _)
    (fun _ _ => s.over X _)

@[simp] lemma label_solve (X x) : P.label T (P.solve s X x) = x.val := rfl

lemma valF_solve (X x f) :
    P.valF T (P.solve s X x) f = s.y X (P.atKer x f) := rfl

lemma solve_natural {X Y : C} (u : X ⟶ Y) (x) :
    P.res T u (P.solve s Y x) = P.solve s X x :=
  P.packets_ext T rfl fun _ => s.natural u _

abbrev kerGr (W) := P.gr.sub (P.ker W) (P.ker_stable W)

lemma solve_degree (X) :
    (P.kerGr W).Degree (P.packetGr T X) 0 (P.solve s X) :=
  Grade.degree_zero_iff.mpr fun _ _ => P.packets_ext T rfl fun _ =>
    congrArg (s.y X) (Subtype.ext (P.balance ..).symm)

/-- Solver as a lift system. -/
def solver : (P.kernel T r W).Lift where
  y := P.solve s
  degree := P.solve_degree s
  natural := P.solve_natural s
  over _ _ := rfl

variable {s}

/-- The selected kernel has a splitting retraction, for *every* choice of global
linear graded lifts (`P.solver` exhibits one given linear lifts in the input).
The proof is the column disjointness theorem, applied probe-by-probe.
-/
theorem splitting [SplitResult] (h : T.Detected J W)
    (hB : a.From 0) (hP : P.gr.From 1) :
    Nonempty ((P.kernel T r W).Splitting J) :=
  SplitResult.split (P.detected r h) hB hP

end Family
end OAI.NumberTheory.Langlands.Hyper
