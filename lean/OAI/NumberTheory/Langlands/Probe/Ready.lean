module

public import OAI.NumberTheory.Langlands.ScaleDef
public import OAI.NumberTheory.Langlands.Probe.VerticalAPI
public import OAI.NumberTheory.Langlands.Probe.Single
public import OAI.NumberTheory.Langlands.Probe.CurryAPI
public import OAI.NumberTheory.Langlands.Probe.Orchid
public import OAI.NumberTheory.Langlands.Probe.MeshStack
public import OAI.NumberTheory.Langlands.Probe.Reindex
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Reduction of ForecastAPI to unary cases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {d : ι → ℕ} {e : κ → ℕ} {C D A B : TriCat.{0}} {r : TollRate}

section

variable {Γ : (ι → ℤ) → C ⥤ A} {P : Price A} {V : (ι → ℂ) → Price C}

lemma Forecast.tuned {Δ : (ι → ℤ) → D ⥤ B} {Q : Price B} {W}
    (h : Forecast d Δ Q W r) (f : C → D)
    (m : ∀ z ∈ upper, ∀ X, Tuned (V z) X (W z) (f X))
    (k : ∀ x X, Tuned P ((Γ x).obj X) Q ((Δ x).obj (f X)))
    (ex : ∀ x, TriCat.Exact (Γ x))
    (c : ∀ z, (V z).Complete) :
    Forecast d Γ P V r where
  exact := ex
  complete := c
  continuousOn := Tuned.continuousOn f m h.continuousOn
  charge X := by
    obtain ⟨p,s,u,v⟩ := h.charge (f X)
    exact ⟨p,s,fun x => (k x X).charge.trans (u x),
      fun z hz => (m z hz X).charge.trans (v z hz)⟩
  issue hz := {
    ge x _ j hx := (k ..).ge.mpr ((h.issue hz).ge x j ((m _ hz _).ge.mp hx))
    low x _ j hx := (k ..).low.mpr ((h.issue hz).low x j ((m _ hz _).low.mp hx))
  }
  redeem hz := {
    ge x v := (m _ hz _).ge.mpr ((h.redeem hz).ge x (fun i hi => (k ..).ge.mp (v i hi)))
    low x v := (m _ hz _).low.mpr ((h.redeem hz).low x (fun i hi => (k ..).low.mp (v i hi)))
  }
  meter hz := {
    eval b X := by rw [(m _ hz X).mass, (k _ X).mass]; exact (h.meter hz).eval b _
    recover b X _ pos t := by
      rw [(m _ hz X).mass]
      refine (h.meter hz).recover b _ pos (fun y hy => ?_)
      rw [← (k y X).mass]
      exact t y hy
  }

lemma Forecasted.of_equivalence {Δ : (ι → ℤ) → D ⥤ A} (h : Forecasted d Δ r)
    (F : C ⥤ D) [F.IsEquivalence] (e : TriCat.Exact F)
    (ex : ∀ x, TriCat.Exact (Γ x))
    (iso : ∀ x X, Nonempty ((Γ x).obj X ≅ (Δ x).obj (F.obj X))) :
    Forecasted d Γ r := by
  intro P
  obtain ⟨W,m⟩ := h P
  have s (z) := (W z).restricts_equivalence e
  exact ⟨_,m.tuned F.obj (fun z _ => Tuned.display (s z).display)
    (fun x X => .of_iso (iso x X)) ex
    (fun z => (s z).display.complete (m.complete z))⟩

end

namespace Relabel

variable (g : Relabel d e)

omit [Fintype ι] [Fintype κ] in
lemma onto {G : Type} : Function.Surjective (g.level (G := G)) :=
  fun y => ⟨g.symm.level y, by ext; simp [symm]⟩

omit [Fintype ι] [Fintype κ] in
lemma box_iff (x y) : y ∈ box d x ↔ g.level y ∈ box e (g.level x) := by
  unfold box
  simp only [Set.mem_ofPred_eq]
  rw [← g.e.forall_congr_right]
  simp [g.dim]

lemma toll_eq (x) : toll x = toll (g.level x) := by
  rw [toll, toll, ← g.e.sum_comp]; rfl

lemma left_eq (z x) : left d z x = left e (g.level z) (g.level x) := by
  rw [left, left, ← g.e.sum_comp]
  simp only [g.dim]
  rfl

lemma right_eq (z x) : right d z x = right e (g.level z) (g.level x) := by
  rw [right, right, ← g.e.sum_comp]
  simp only [g.dim]
  rfl

omit [Fintype ι] [Fintype κ] in
lemma temp {z x R} (b : Temperate z x R) : Temperate (g.level z) (g.level x) R :=
  ⟨fun _ => b.1 _, fun _ => b.2 _⟩

variable {Γ : (κ → ℤ) → C ⥤ A} {P : Price A}

lemma forecast {V} (h : Forecast e Γ P V r) :
    Forecast d (Γ ∘ g.level) P (V ∘ g.level) r where
  exact x := h.exact _
  complete z := h.complete _
  continuousOn := h.continuousOn.comp g.reframe.continuous.continuousOn g.reframe.mem
  charge X := (h.charge X).change g g.level (fun _ => ⟨1,0,fun _ => by simp⟩)
    (fun _ => rfl) (fun _ => rfl) g.reframe.mem
  issue hz := {
    ge x j b v := by
      rw [g.right_eq, g.toll_eq]
      exact (h.issue (g.reframe.mem hz)).ge (g.level x) ((g.box_iff ..).mp b) v
    low x j b v := by
      rw [g.left_eq, g.toll_eq]
      exact (h.issue (g.reframe.mem hz)).low (g.level x) ((g.box_iff ..).mp b) v
  }
  redeem hz := {
    ge x t := by
      rw [g.left_eq]
      apply (h.redeem (g.reframe.mem hz)).ge (g.level x)
      rintro j
      obtain ⟨i,rfl⟩ := g.onto j
      rw [← g.toll_eq]
      exact fun b => t i ((g.box_iff ..).mpr b)
    low x t := by
      rw [g.right_eq]
      apply (h.redeem (g.reframe.mem hz)).low (g.level x)
      rintro j
      obtain ⟨i,rfl⟩ := g.onto j
      rw [← g.toll_eq]
      exact fun b => t i ((g.box_iff ..).mpr b)
  }
  meter hz := {
    eval b X := (h.meter (g.reframe.mem hz)).eval (g.temp b) X
    recover b X _ pos t := by
      apply (h.meter (g.reframe.mem hz)).recover (g.temp b) X pos
      intro y
      obtain ⟨i,rfl⟩ := g.onto y
      exact fun m => t i ((g.box_iff ..).mpr m)
  }

lemma forecasted (h : Forecasted e Γ r) : Forecasted d (Γ ∘ g.level) r :=
  fun P => ⟨_,g.forecast (h.forecast P)⟩

end Relabel

/-- Ready to price with uniform estimates. -/
def Ready (d : ι → ℕ) : Prop :=
  ∃ r, ∀ (T : DGCat.{0}) [Stable T], Forecasted d (tests ℤ d T) r

namespace Ready

lemma relabel (g : Relabel d e) : Ready e → Ready d := by
  rintro ⟨r,h⟩
  refine ⟨r,fun T _ => ?_⟩
  have := g.symm.equivalence (G := ℤ) T
  refine (g.forecasted (h T)).of_equivalence (g.symm.res T).h (g.symm.res T).exact
    (eval_exact _ _ _) (fun x X => ?_)
  change Nonempty (_ ≅ ((g.symm.res T).h ⋙ eval ℤ e T (g.level x)).obj X)
  rw [Relabel.eval_res, show g.symm.level (g.level x) = x by ext; simp [Relabel.symm]]
  exact ⟨Iso.refl _⟩

section

variable [IsEmpty ι] (d : ι → ℕ)

lemma empty_forecasted (C : TriCat.{0}) : Forecasted d (fun _ => 𝟭 C) 1 := by
  intro P
  refine ⟨fun _ => P.val, ?_⟩
  exact {
    exact _ := C.exact_id
    complete _ := P.property
    continuousOn := continuousOn_const
    charge X := ⟨MvPolynomial.C (P.val.Z X), isEmptyElim, by simp, by simp⟩
    issue _ := {
      ge _ _ _ v := by simpa [right,toll]
      low _ _ _ v := by simpa [left,toll]
    }
    redeem _ := {
      ge _ v := by simpa [left,toll] using v _ (zero_mem_box_zero d)
      low _ v := by simpa [right,toll] using v _ (zero_mem_box_zero d)
    }
    meter _ := {
      eval _ _ := by simp [TollRate.one_cost]
      recover _ _ _ _ h := by simpa [TollRate.one_cost] using h 0 (fun i => isEmptyElim i)
    }
  }

variable [OrchidAPI.{0}] (T : DGCat.{0}) [Stable T]

lemma empty_equiv : (eval ℤ d T 0).IsEquivalence := by
  have b (X Y : (cat ℤ d T).Obj) : Function.Bijective ((see 0).map (X := X) (Y := Y)) := by
    obtain ⟨L,η,f,o,v,w⟩ := peel X 0
    obtain ⟨_,_,t⟩ := (cat ℤ d T).triCat.cone f
    have : IsIso f := t.iso₁_iff.mpr (box_detects 0 (fun x _ => by
      rw [show x = 0 from Subsingleton.elim ..]
      exact (sees_exact 0 t).iso₁_iff.mp w))
    have c : Orchid (𝟙 (cell X 0)) :=
      o.of_iso (.refl _) (asIso f) (by simpa)
    simpa using c Y
  exact {
    full := ⟨fun {_ _} => (b _ _).2⟩
    faithful := ⟨fun h => (b _ _).1 h⟩
    essSurj := ⟨fun A => by
      obtain ⟨X,η,o⟩ := (garden d T).some 0 A
      have := o.iso
      exact ⟨X,⟨(asIso η).symm⟩⟩⟩
  }

lemma empty : Ready d := by
  refine ⟨1,fun T _ => ?_⟩
  have := empty_equiv d T
  refine (empty_forecasted d T.triCat).of_equivalence (eval ℤ d T 0)
    (eval_exact ..) (eval_exact _ _ _) (fun x X => ?_)
  rw [show x = 0 from Subsingleton.elim ..]
  exact ⟨Iso.refl _⟩

end

variable [CurryAPI.{0}] [Price.RelationAPI]

lemma sum : Ready d → Ready e → Ready (Sum.elim d e) := by
  rintro ⟨r,h⟩ ⟨s,k⟩
  refine ⟨r*s,fun T _ => ?_⟩
  let c := axisCurry ℤ d e T
  have := c.equiv
  refine ((k T).stack (h _)).of_equivalence c.cur.h c.cur.exact (eval_exact _ _ _)
    (fun x X => ?_)
  have i := c.corner (x ∘ Sum.inl) (x ∘ Sum.inr)
  rw [show Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x from
    funext (by rintro (_|_) <;> rfl)] at i
  exact ⟨i.some.symm.app X⟩

variable [OrchidAPI.{0}]

lemma of_each (h : ∀ i, Ready (one (d i))) : Ready d := by
  refine axes_induction (fun _ _ d => (∀ i, Ready (one (d i))) → Ready d)
    (fun _ => empty _) (fun v _ p => sum (p (.inl ())) (v (fun i => p (.inr i))))
    (fun g v p => relabel g (v (fun i => ?_))) ι d h
  rw [← g.dim]
  exact p _

theorem api (h : ∀ n, Ready (one n)) : ForecastAPI where
  availability _ := of_each (fun _ => h _)

end Ready
end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe

open DG

/-- Vertical strengthening of the unary finite forecast theorem. -/
def Atlas (d : ℕ) : Prop :=
  ∃ r : TollRate, ∀ (A : DGCat.{0}) [Stable A] (P : Price A.triCat), P.Complete →
    ∃ V, Forecast (one d) (tests ℤ (one d) A) P V r ∧
      ∀ c : ℝ, 0 < c → Vertical d (fun z => V (pt (z * c)))

lemma Atlas.ready {d} (h : Atlas d) : Ready (one d) := by
  obtain ⟨r,t⟩ := h
  exact ⟨r,fun A _ P => (t A P.val P.property).imp (fun _ => And.left)⟩

end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory

/-- Vertical theorem for multiaffine banners on affine diagonals (seam). -/
class RainbowAPI : Prop where
  vertical {ι : Type} [Fintype ι] {C D : TriCat.{0}}
    {Γ : (ι → ℤ) → C ⥤ D} {P : Price D} {V : (ι → ℂ) → Price C}
    (h : Banner (fun _ => 1) Γ P V)
    (a b : ι → ℂ) (bounds : ∀ x ∈ upper, a + x*b ∈ upper)
    {k : ℝ} (pos : 0 < k) :
    Vertical (Fintype.card ι) (fun z => (V (fun i => a i + z * b i)).scale k 0)

end OAI.NumberTheory.Langlands.Probe
