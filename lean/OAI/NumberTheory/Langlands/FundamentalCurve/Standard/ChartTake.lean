module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Audition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Ramp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckSections

/-!
# Taking sections at chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]


open Opposite

section Deck
open Record Record.Chart
universe u
variable {κ : Cardinal.{0}} (X : Chart κ (Aff k))

omit [Points k] in
theorem take_sheet (P : X.model.Testᵒᵖ ⥤ ModuleCat.{u} ℂ)
    (x : P.obj (op X.universal)) (h : ∀ m, P.map (X.step m).op x = x) :
    ∃ s : Γₘ P, s.app X.universal = x := by
  have ind {a : X.model.Test} {p q : a ⟶ X.universal} (r : LiftRel p q) :
      P.map p.op x = P.map q.op x := by
    induction r with
    | rel _ _ j =>
      obtain ⟨m,rfl⟩ := j
      rw [op_comp, P.map_comp, ConcreteCategory.comp_apply, h]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  refine ⟨Γₘ.mk (fun a => P.map (toChart a).op x) (fun {a b} f => ?_), ?_⟩
  · rw [ind (toChart_rel f), op_comp, P.map_comp, ConcreteCategory.comp_apply]
  · change P.map (toChart _).op x = _
    simp
omit [Points k] in
theorem take_deck {G : Type} [Group G] (D : Deck X.model G)
    (P : D.quot.Testᵒᵖ ⥤ ModuleCat.{u} ℂ)
    (x : P.obj (op (D.incl.obj X.universal)))
    (row : ∀ m, P.map (D.incl.map (X.step m)).op x = x)
    (tags : ∀ g, g = 1 ∨ ∃ u, D.tag u = g ∧ P.map u.op x = x) :
    ∃ s : Γₘ P, s.app _ = x := by
  obtain ⟨s,e⟩ := take_sheet X (D.upstairs P) x row
  have fixed g : D.pull g s = s := by
    rcases tags g with rfl | ⟨u,h,q⟩
    · exact D.pull_one s
    apply Γₘ.ext
    intro a
    rw [← (D.pull g s).natural (toChart a), ← s.natural (toChart a)]
    erw [D.pull_at g u h, e,q]
  exact ⟨(D.invariants P).symm ⟨s,fixed⟩,e⟩
end Deck

namespace Canvas

open Shape Songbook

variable {C : Canvas k} (U : C.Scorebook)
abbrev plate (C : Canvas k) (i : Shape) : C.span.total.Test :=
  (C.span.incl ⟨i⟩).obj (C.chart _)

abbrev front (i : Shape) : Deco (CommAlgCat.of k (C.stage i).Chart) := U.dec (C.plate i)

variable {i j : Shape}

omit [Points k] in
theorem frontMap (f : C.Arrow i j) (p : C.Plan f) :
    (front U j).Hom (front U i) (C.base f p) := by
  obtain ⟨u,e⟩ := Overlay.send_surjective C.deck (x := C.plate i) (y := C.plate j)
    (C.system.door (Record.transport ..) f p)
  have h : (front U j).Hom (front U i) (baseMap u).unop := U.hom u
  erw [← Overlay.send_base C.deck, e, Record.System.base_door] at h
  exact h

variable (a : C.Phases) (ρ : C.Co ⟨j⟩ ι)

def panel (f : C.Arrow i j) (p : C.Plan f) :
    LeafMat (CommAlgCat.of k (C.stage i).Chart) ι ι :=
  ⟨fun x => (ρ (a.val f p x)⁻¹).val,
    Units.continuous_val.comp (ρ.continuous.comp (a.val f p).continuous.inv)⟩

def sweep (f : C.Arrow i j) (p : C.Plan f) :
    Col ι (front U j).O →ₗ[ℂ] Col ι (front U i).O :=
  warp (frontMap U f p) (panel a ρ f p)
abbrev seeds : Sections U a.card ρ →ₗ[ℂ] Col ι (front U j).O :=
  look (C.chart _)

omit [DecidableEq ι] in
private theorem overEq {R S : CommAlgCat k} {d : Deco R} {e : Deco S}
    {m n : LeafMat S ι ι} {f g : R ⟶ S} (h : d.Hom e f) (h' : d.Hom e g)
    (u : f = g) (v : ∀ x, m x = n x) : warp h m = warp h' n := by
  subst g
  rw [ContinuousMap.ext v]

theorem sweep_seeds (f : C.Arrow i j) (p : C.Plan f)
    {σ} (h : Echoes f.base ρ σ) (x) :
    seeds U a σ (reverb U a.card h x) = sweep U a ρ f p (seeds U a ρ x) := by
  obtain ⟨u,e⟩ := Overlay.send_surjective C.deck (x := C.plate i) (y := C.plate j)
    (C.system.door (Record.transport ..) f p)
  have idx : u.idx = f.base := by
    erw [← Overlay.send_deg C.deck,e]
    rfl
  refine (play_arrow _ x u idx).trans ?_
  refine DFunLike.congr_fun (overEq _ _ ?_ (fun z => ?_)) _
  · erw [← Overlay.send_base C.deck,e,Record.System.base_door]; rfl
  · rw [lab_apply, a.card.label_lab]
    change (ρ (a.chords.total (Record.transport ..) (Overlay.send C.deck u) z)).val = _
    erw [e, Record.System.Chords.total_door]
    rfl

theorem sweep_loop (g) (p : C.Plan (C.loop j g)) x :
    sweep U a ρ _ p (seeds U a ρ x) = seeds U a ρ x := by
  have h : Echoes (C.loop j g).base ρ ρ := echoes_iff.mpr fun _ => rfl
  erw [← sweep_seeds _ _ _ _ _ h,reverb, play_id]
theorem sweep_now (r : C.Rows j) x :
    sweep U a ρ _ (C.now r) (seeds U a ρ x) = seeds U a ρ x :=
  sweep_loop _ _ _ 1 (C.now r) x

theorem seeds_lift (y)
    (row : ∀ r, sweep U a ρ _ (C.now r) y = y)
    (tag : ∀ g, g = 1 ∨ ∃ p : C.Plan (C.loop j g), sweep U a ρ _ p y = y) :
    ∃ x, seeds U a ρ x = y := by
  let D := C.deck ⟨j⟩
  refine take_deck (C.system.chart _) D.deck
    (LineForms (node U ⟨j⟩) ((a.card.label.T _).push ρ)) y ?_ ?_
  · intro r
    refine Eq.trans ?_ (row r)
    refine DFunLike.congr_fun (overEq _ _ ?_ (fun z => ?_)) _
    · change (baseMap (D.deck.incl.map ((C.system.chart (index _ j)).step r))).unop = _
      erw [DisplayMap.base_map,Record.Chart.base_step]
      exact congrArg Quiver.Hom.unop (C.system.run_identityPlan r).symm
    · change (ρ ((a.card.label.T ⟨j⟩).trans
        (D.deck.incl.map ((C.system.chart (index _ j)).step r)) z)).val = _
      erw [a.trans_incl,Record.Chord.trans_step]
      rfl
  · intro g
    rcases tag g with h | ⟨p,h⟩
    · exact Or.inl h
    let x := C.chart ⟨j⟩
    obtain ⟨u,e⟩ := D.surj (a := x) (b := x) (C.system.door (Record.transport ..) _ p) rfl
    refine Or.inr ⟨u, ?_, Eq.trans ?_ h⟩
    · erw [← D.tagged,e]; rfl
    refine DFunLike.congr_fun (overEq _ _ ?_ (fun z => ?_)) _
    · erw [← D.base,e,Record.System.base_door]
    · change (ρ ((a.card.label.T ⟨j⟩).trans u z)).val = _
      erw [a.trans_formula,e,Record.System.Chords.total_door]; rfl
theorem seeds_injective : Function.Injective (seeds U a ρ) := by
  intro x y e
  refine lines_ext (fun Z => ?_)
  obtain ⟨u⟩ := C.reaches Z
  rw [← warp_look x u,← warp_look y u]
  exact congrArg _ e

theorem seeds_small [HaveOmega k] (x) :
    Lines.Small x ↔ ∀ i, (front U j).Small (fun n => seeds U a ρ (x n) i) :=
  Lines.chart_small C.reaches _

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
