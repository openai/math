module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Intrinsic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Ladder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Daylight

/-!
# Coefficient comparison under alignment

We exhibit the span along which identification takes place, also after
restriction to the field subgroups, and show compatibility of
bundle classification. See FC:over:quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery

open CategoryTheory Sites

variable {k : Type} [CommRing k]
  {D E C : Display k} {G H K N : Type} [Group G] [Group H] [Group K] [Group N]
  {S : Deck D G} {T : Deck E H}


/-- Equivariant dense span for the deck presentations, over the given motion
identification. Special case: field actions. The bottom legs extend over the
tagged presentations as well. -/
structure Arc (S : Deck D G) (T : Deck E H) (φ : G ≃* H) where
  apex : Display k
  [site : IsSite apex]
  deck : Deck apex G
  src : deck.Ladder S (MonoidHom.id _)
  tgt : deck.Ladder T φ.toMonoidHom
  src_top : IsDense src.top
  tgt_top : IsDense tgt.top

attribute [instance] Arc.site

namespace Arc

variable {φ : G ≃* H} (w : Arc S T φ)


/-- Arc for field actions. For a compass, take ψ to be the
`field` equivalence; comm by `field_subtype`. -/
def pre (i : K →* G) (j : N →* H) (ψ : K ≃* N) (comm : ∀ x, j (ψ x) = φ (i x)) :
    Arc (S.pre i) (T.pre j) ψ where
  apex := w.apex
  deck := w.deck.pre i
  src := w.src.pre i i (.id _) (fun _ => rfl)
  tgt := w.tgt.pre i j ψ.toMonoidHom comm
  src_top := w.src_top
  tgt_top := w.tgt_top

theorem src_bottom [IsSite D] : IsDense w.src.bottom :=
  letI := w.src_top
  w.src.dense Function.bijective_id

theorem tgt_bottom [IsSite E] : IsDense w.tgt.bottom :=
  letI := w.tgt_top
  w.tgt.dense φ.bijective

/-- At common presentation, source classification via Universal for the
pulled covering. (`plain` for this pulled covering is indeed the pull of
`plain`: `plain_pull`.) -/
theorem classify [IsSite D] (u : SimpleSite D) :
    Universal (S.covering.pull w.src.bottom) :=
  letI := w.src_bottom
  S.pulled_universal u _


variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (ρ : FrameRep (Disc H) ι)

/-- At common presentation the target classification agrees (along φ).
Also on maps: always constant matrices. -/
theorem agrees :
    (ρ.plain T.covering).pull w.tgt.bottom =
    ((ρ.via φ.toMonoidHom).plain S.covering).pull w.src.bottom := by
  refine (T.plain_transport _ _ φ.toMonoidHom w.tgt.tag).trans ?_
  exact (S.plain_transport (ρ.via φ.toMonoidHom) w.src.bottom (.id _) w.src.tag).symm


variable [TopologicalSpace G] [TopologicalSpace H]

/-- In particular continuity is preserved by comparison, and replete.
We give the criterion also directly with an isomorphism of the pullbacks. -/
theorem continuous_match [IsSite D] (u : SimpleSite D)
    {e : G ≃ₜ* H} (w : Arc S T e.toMulEquiv)
    {j} [Fintype j] [DecidableEq j] (σ : FrameRep (Disc G) j)
    (a : ((σ.plain S.covering).pull w.src.bottom).Hom
         ((ρ.plain T.covering).pull w.tgt.bottom))
    (b : ((ρ.plain T.covering).pull w.tgt.bottom).Hom
         ((σ.plain S.covering).pull w.src.bottom))
    (h : b.comp a = .id _) (h' : a.comp b = .id _) :
    σ.Bright ↔ ρ.Bright := by
  rw [← ρ.bright_transport e]
  revert a b
  rw [w.agrees, Deck.plain_pull, Deck.plain_pull]
  intro a b h h'
  have v := w.classify u
  obtain ⟨m, ⟨hm,rfl⟩, -⟩ := v.plain_read _ _ a
  obtain ⟨n, ⟨hn,rfl⟩, -⟩ := v.plain_read _ _ b
  obtain ⟨X,⟨x⟩⟩ := v.hasTest
  exact ⟨fun c => FrameRep.bright_retract _ σ c hn (n := m)
      (congrArg (fun f => f.val X x ()) h'),
    fun c => σ.bright_retract _ c hm (n := n)
      (congrArg (fun f => f.val X x ()) h)⟩

end Arc


variable [IsSite D] [IsSite E] [IsSite C]
  {f : DisplayMap C S.quot} [IsDense f] {g : DisplayMap C T.quot} [IsDense g]
  (a : Deck.Alignment f.view g.view)

/-- The arc for an alignment. Top legs are precisely the legs used to identify
markings and forms. Bottom legs are `down`, so compatible with the original
span by `down_comm` (natural isomorphisms over the slate-action projection).
-/
def alignedArc : Arc S T a.motion where
  apex := a.slates.site
  deck := a.slateAction.deck
  src :=
    let d := upstairs (a.source.down a.slateAction)
    { top := upstairs a.source.route
      arr := d.map
      comp := d.map_comp
      base := d.base_map
      tag := a.source_equivariant
      incl := a.source.down_incl _ }
  tgt :=
    let d := upstairs (a.target.down a.slateAction)
    { top := upstairs a.target.route
      arr := d.map
      comp := d.map_comp
      base := d.base_map
      tag := a.target_equivariant
      incl := a.target.down_incl _ }
  src_top := inferInstanceAs (IsDense (upstairs a.source.route))
  tgt_top := inferInstanceAs (IsDense (upstairs a.target.route))

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
