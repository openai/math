module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.CartProof
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Probe

/-! # More tools for tests

Generic quantification over all points; ideal evaluations.
Also a tactic combinator `eff_aux` for solving side-conditions.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame

open Lean Elab Tactic in
/-- After a tactic, solve all created goals except the last with eff. -/
elab &"eff_aux " t:tactic : tactic => focus do
  evalTactic t
  let gs ← getUnsolvedGoals
  if let last :: _ := gs.reverse then
    for g in gs.dropLast do
      setGoals [g]
      evalTactic (← `(tactic| (eff; done)))
    setGoals [last]

/-- For all local points. -/
def EveryPt {R : Type} [CommRing R] (X : SchFT R)
    (p : ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A], X.X.pt A → Prop) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (x : X.X.pt A), p x

@[scoped effect] lemma semiEveryPt :
    Can (ER R, ESCH R X,
      ALL p : ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A], X.X.pt A → Prop,
        (SYMBOLICPT R X A ρ G x _h, kS G (p x)) ⟶ₑ semi (EveryPt X p)) := by
  eff_intro' R X p
  eff_semi_via EverySp R fun _ _ _ s => ∀ x, X.π.pt x = s → p x
  · eff
  · exact ⟨fun h _ _ _ x => h _ x rfl,fun h _ _ _ _ x _ => h x⟩


def EveryPtAC {R : Type} [CommRing R] (X : SchFT R)
    (p : ∀ ⦃A : Type⦄ [Field A] [IsAlgClosed A], X.X.pt A → Prop) : Prop :=
  ∀ ⦃A : Type⦄ [Field A] [IsAlgClosed A] (x : X.X.pt A), p x

scoped macro "ACPT " R:term:max ppSpace X:term:max ppSpace
    A:ident r:ident G:ident x:ident h:ident ", " t:term : term =>
  `(ACMODEL $R $A $r $G,
    ALL ($x:ident : Scheme.pt (SFT.X $X) $A)
        ($h:ident : Scheme.Hom.pt (SFT.π $X) $x = Sp.pt $r),
      kPt $G $X $x ⟶ₑ $t)

@[scoped effect] lemma semiEveryPtAC :
    Can (ER R, ESCH R X,
      ALL p : ∀ ⦃A : Type⦄ [Field A] [IsAlgClosed A], X.X.pt A → Prop,
        (ACPT R X A ρ G x _h, kS G (p x)) ⟶ₑ semi (EveryPtAC X p)) := by
  eff_intro' R X p
  eff_semi_via EveryAC R fun _ _ _ ρ => ∀ x, X.π.pt x = Sp.pt ρ → p x
  · eff
  · exact ⟨fun h _ _ _ x => h _ x (Sp.pt_toRingHom _).symm,fun h _ _ _ _ x _ => h x⟩

/-! ## On a subscheme -/

open Scheme.IdealSheafData

lemma eval_bot_iff {A : Type} [CommRing A] {X : Scheme.{0}} (I : X.IdealSheafData) (x : X.pt A) :
    I.eval x = ⊥ ↔ x ∈ Set.range I.subschemeι.pt :=
  eval_eq_bot_iff_exists ..


@[scoped effect] lemma evalBotP :
    Can (SL D A δ G, RR R, ESCH R X, INPUT I : X.X.IdealSheafData,
      ALL x, kPt G X x ⟶ₑ kP G (I.eval x = ⊥)) := by
  simp only [eval_bot_iff]
  eff

lemma introIdeal :
    Can (ER R, ESCH R X, ALL I : X.X.IdealSheafData,
      (SYMBOLICPT R X A ρ G x _h, kP G (I.eval x = ⊥)) ⟶ₑ getE I) := by
  simp only [eval_bot_iff]
  exact introClosed

@[scoped effect] lemma rangeP :
    Can (SL D A δ G, RR R, ESCH R X Y, INPUT f : X ⟶ Y,
      ALL y, kPt G Y y ⟶ₑ kP G (y ∈ Set.range f.hom.pt)) := by
  eff_intro' D A δ G R X Y f y
  let z : Y.pt (Y.π.pt y) := ⟨y,rfl⟩
  eff_have : kPt G Y z.1
  · eff_change kPt G Y y; eff
  eff_kvia ∃ x, f.pt x = z
  · eff
  · exact (ImmTest.range_iff f z).symm

/-- Scheme structure for the source of a mono, with induced frame. -/
def monoData {R : Type} [CommRing R] [ERep R] {X Y : SchFT R}
    [AGFrame Y] (f : X ⟶ Y) [Mono f.hom] : ETask :=
  letI := ofMono Y f
  schemeData X ∧ₑ getE f


lemma introMonoData :
    Can (ER R, ESCH R Y, ALL (X : SchFT R) (f : X ⟶ Y) [Mono f.hom],
      (SYMBOLICPT R Y A ρ G y _h, kP G (y ∈ Set.range f.hom.pt)) ⟶ₑ
      monoData f) := by
  eff_intro' R Y X f +rangeTest
  let := ofMono Y f
  eff_change schemeData X ∧ₑ getE f
  eff_have : getE (arity X)
  · eff_change getE (arity Y); eff
  eff_have : schemeData X
  · eff_aux eff_apply introScheme
    eff_intro' A ρ G a b
    let α : Vars Y → A := a
    let β : Vars Y → A := b
    eff_have ha : kTuple G α
    · eff_change kTuple G a
      eff
    eff_have hb : kTuple G β
    · eff_change kTuple G b
      eff
    eff_kvia ∃ h : shares Y (Sp.pt ρ) α β, h.choose.val ∈ Set.range f.hom.pt
    · eff_apply proof_existsP
      · eff_apply sharesP R A ρ G R Y (Sp.pt ρ) α β <;> eff
      eff_intro h
      eff_have : kPt G Y h.choose.val
      · eff_apply pointOfName R A ρ G R Y (Sp.pt ρ) h.choose α h.choose_spec.1 <;> eff
      eff_apply rangeTest A ρ G h.choose.val h.choose.prop
      all_goals eff
    · constructor
      · rintro ⟨h, x, hx⟩
        have hv := (f.pt_over x).symm.trans ((congrArg Y.π.pt hx).trans h.choose.prop)
        have ha : names (X := Y) a (f.hom.pt x) := hx.symm ▸ h.choose_spec.1
        have hb : names (X := Y) b (f.hom.pt x) := hx.symm ▸ h.choose_spec.2
        exact ⟨⟨x, hv⟩, ha, hb⟩
      · rintro ⟨x, ha, hb⟩
        have hfa : names (X := Y) α (f.pt x).val := ha
        have h : shares Y (Sp.pt ρ) α β := ⟨f.pt x, hfa, hb⟩
        exact ⟨h, x.val, congrArg Subtype.val (uniqueNamed hfa h.choose_spec.1)⟩
  eff_split
  · eff
  eff_aux eff_apply introHom
  eff_intro' A ρ G x _
  eff_change kNames G X x
  eff

end OAI.NumberTheory.Transcendence.Effective.Symbolic

namespace OAI.NumberTheory.Transcendence.Effective

/-- Computing a morphism by its composite with a mono.
For use with `eff_apply`, typically with `(_h := ...)`. -/
lemma SchEff.cancelMono [SchAPI] :
    Can (ERING R, ESCH R X Y Z, INPUT (i : Y ⟶ Z) (g : X ⟶ Z),
      ALL [Mono i] (f : X ⟶ Y) (_h : f ≫ i = g), getE f) := by
  eff_intro' R X Y Z i g f h
  eff_search_eq fun x => x ≫ i = g
  · intro; rw [← h]; exact cancel_mono i
  · eff
  · eff

lemma SchEff.cancelCart [SchAPI] :
    Can (ERING R S, ESCH R X Y, ESCH S X' Y',
      INPUT (u : Sp R ⟶ Sp S) (b : Cart u Y Y') (f : X ⟶ Y) (i : X' ⟶ Y'),
        ALL [Mono i.hom] (a : Cart u X X') (_h : a.Comm b f i), getE a) := by
  eff_intro' R S X Y X' Y' u b f i a h
  eff_search_eq fun c => c.Comm b f i
  · intro c
    refine ⟨fun e => Cart.ext ?_,by rintro rfl; exact h⟩
    rw [← cancel_mono i.hom, ← h.eq, ← e.eq]
  · eff
  · eff

end OAI.NumberTheory.Transcendence.Effective
