module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lines
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Deck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape
public import OAI.Analysis.Langlands.Char

/-!
# Observables on a bundle with linearization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via Filter Topology Shape
variable {k : Type} [Field k] [Points k]
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
variable {D : Display k}

namespace Monitor

open Analysis.Langlands

variable (S : Deck D Time) (U : Deco.Family D) (W : FrameLaw S.quot ι)

/-- The flow computation is by harmonic pullback and linearization, along
any tagged arrow. `B` redundant to avoid casts. -/
structure Computes (B : FrameLaw D ι) (r : Time → Module.End ℂ (Lines U B)) : Prop where
  forget : W.pull S.incl = B
  pull (t) {X Y} (f : S.incl.obj X ⟶ S.incl.obj Y) : S.tag f = t → ∀ x, ∃ h :
    (U.dec Y).Hom (U.dec X) (baseMap f).unop,
    look X (r t x) = warp h (dropGL (W.trans f)) (look Y x)

variable {S U W}
variable {B : FrameLaw D ι} (r : Time → Module.End ℂ (Lines U B))

def continuousTest : Prop :=
  ∀ x (t : ℕ → Time) y, Tendsto t atTop (𝓝 y) →
    Lines.Converges (fun n => r (t n) x) (r y x)

def eigenspace (s : ℝ) : Submodule ℂ (Lines U B) where
  carrier := {x | ∀ z, r z x = timeExp (1/2 + Complex.I * s) z • x}
  zero_mem' _ := by rw [map_zero,smul_zero]
  add_mem' h g z := by rw [map_add,h z,g z,smul_add]
  smul_mem' _ _ h z := by rw [map_smul,h z,smul_comm]

def dimensions (s : ℝ) : ℕ := Module.finrank ℂ (eigenspace r s)

variable (S U W) in
/-- Result of a reading. -/
def Sample (c : Prop) (d : ℝ → ℕ) : Prop :=
  ∃ B r, Computes S U W B r ∧ c = continuousTest r ∧ d = dimensions r

variable {r} {c c' : Prop} {d d' : ℝ → ℕ}

theorem Computes.sample (h : Computes S U W B r) :
    Sample S U W (continuousTest r) (dimensions r) :=
  ⟨_,_,h,rfl,rfl⟩

theorem Sample.unique (h : Sample S U W c d) (h' : Sample S U W c' d') :
    c = c' ∧ d = d' := by
  obtain ⟨B,r,hr,rfl,rfl⟩ := h
  obtain ⟨B',r',hr',rfl,rfl⟩ := h'
  obtain rfl : B = B' := hr.forget.symm.trans hr'.forget
  suffices r = r' from this ▸ ⟨rfl,rfl⟩
  funext t
  refine LinearMap.ext fun x => lines_ext fun X => ?_
  obtain ⟨_,e⟩ := hr.pull t _ (S.tag_shift t X) x
  obtain ⟨_,e'⟩ := hr'.pull t _ (S.tag_shift t X) x
  exact e.trans e'.symm
section
variable {l : Type} [Field l] [Points l] {E : Display l}
variable {T : Deck E Time} {V : Deco.Family E} {W' : FrameLaw T.quot ν} {B' : FrameLaw E ν}
variable (r) (e : Lines U B ≃ₗ[ℂ] Lines V B')

theorem transfer
    (small : ∀ x, Lines.Small (fun n => e (x n)) ↔ Lines.Small x)
    (forget : W'.pull T.incl = B')
    (pull : ∀ t {X Y} (f : T.incl.obj X ⟶ T.incl.obj Y), T.tag f = t → ∀ x, ∃ h :
      (V.dec Y).Hom (V.dec X) (baseMap f).unop,
      look X (e (r t x)) = warp h (dropGL (W'.trans f)) (look Y (e x))) :
    Sample T V W' (continuousTest r) (dimensions r) := by
  let r' := fun t => e.conj (r t)
  have act (t) (x) : r' t (e x) = e (r t x) := by simp [r']
  refine ⟨B', r', ⟨forget, ?_⟩, ?_, ?_⟩
  · intro t X Y f hf x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [act]
    exact pull _ _ hf x
  · unfold continuousTest Lines.Converges
    conv_rhs => rw [e.surjective.forall]
    simp_rw [act,← map_sub,small]
  · funext s
    have he : eigenspace r s = (eigenspace r' s).comap e.toLinearMap :=
      Submodule.ext fun x => forall_congr' fun z => by
        rw [← e.injective.eq_iff,map_smul]
        exact (act _ _).symm ▸ Iff.rfl
    rw [dimensions, dimensions, he]
    exact LinearEquiv.finrank_eq (e.ofSubmodule' _)
end
section Change

variable {J : FrameLaw S.quot ν}

abbrev fiddle (a : W.single.Hom J.single) :
    StringMap (.id D) (W.pull S.incl) (J.pull S.incl) where
  value X := ⟨_, (continuous_apply ()).comp (a.val (S.incl.obj X)).continuous⟩
  natural f p := by
    have e := a.natural (S.incl.map f) p ()
    rw [locMap,DisplayMap.base_map] at e
    exact e

variable (a : W.single.Hom J.single) (b : J.single.Hom W.single)

abbrev tune (a : W.single.Hom J.single) (U : Deco.Family D) :=
  (fiddle a).lines (U := U) (V := U) (fun _ => Deco.hom_id _)

theorem look_tune (x X) : look X (tune a U x) =
    warp (U.dec X).hom_id ((fiddle a).value X) (look X x) := rfl

theorem tune_left (ba : ∀ X p, b.val X p () * a.val X p () = 1) :
    Function.LeftInverse (tune b U) (tune a U) := fun _ => lines_ext fun X => by
  rw [look_tune,look_tune,warp.comp _ _ (U.dec X).hom_id
    (c := .const _ 1) (by simp) (fun p => by simp; exact ba _ _)]
  exact warp.id _ (fun _ => rfl) rfl _
theorem small_tune [HaveOmega k] {x} (hx : Lines.Small x) :
    Lines.Small (fun n => tune a U (x n)) :=
  (fiddle a).small_lines _ hx

/-- Invariance under any isomorphism of linearized bundles (in frames). -/
theorem Sample.change [HaveOmega k] (h : Sample S U W c d)
    (ba : ∀ X p, b.val X p () * a.val X p () = 1)
    (ab : ∀ X p, a.val X p () * b.val X p () = 1) :
    Sample S U J c d := by
  obtain ⟨b₀,q,hq,rfl,rfl⟩ := h
  obtain rfl : b₀ = W.pull S.incl := hq.forget.symm
  refine transfer q {
    toLinearMap := tune a U, invFun := tune b U,
    left_inv := tune_left a b ba, right_inv := tune_left b a ab } ?_ rfl ?_
  · refine fun x => ⟨fun hx => ?_, small_tune _⟩
    have hx' : Lines.Small (fun n => tune b U (tune a U (x n))) := small_tune b hx
    simpa only [tune_left a b ba _] using hx'
  intro t X Y f hf x
  obtain ⟨g,hg⟩ := hq.pull t f hf x
  refine ⟨g,?_⟩
  change look X (tune a U _) = warp _ _ (look Y (tune a U _))
  rw [look_tune,look_tune,hg]
  refine warp.sq _ _ _ _ (by simp) (fun p => ?_) _
  simp
  exact a.natural f p ()

end Change

end Monitor
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
