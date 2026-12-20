module
public import OAI.NumberTheory.RankCircuits.MW.Joint.TicketJoin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally Book Label Ticket IPred

set_option synthInstance.maxSize 4096
set_option autoImplicit false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj} {I : NSA.Obj.{0}}

/-- A single-site penalty, as a charge against a joint mask of independent
opponents. -/
theorem Book.Label.Diamond.pays
    {a b c d : B.Label X} {p} (h : a.Diamond b c d p)
    {U V} (u : a.Cheap U) (v : a.Cheap V)
    {M : B.Ticket X}
    (l : c.cut V ⊔ d.cut ⊤ ≤ M)
    (r : M ≤ a.cut V ⊔ b.cut ⊤) :
    (c.cut U).m M =ₐ[B.r] a.pen b V U := by
  have i : a.cut V ⊔ b.cut ⊤ ≤ c.cut V ⊔ b.cut ⊤ :=
    supLE (h.span v) sub₂
  have up : (c.cut U).m (c.cut V ⊔ b.cut ⊤) ≤ₐ[B.r]
      (a.cut U).m (a.cut V ⊔ b.cut ⊤) :=
    charge ((h.left.cutLE le_rfl).trans sub₁) i
  have dn : (a.cut U).m (a.cut V ⊔ b.cut ⊤) ≤ₐ[B.r] (c.cut U).m M :=
    charge ((h.span u).trans (lub le_rfl sub₂)) r
  have j : c.cut U ⊔ c.cut V ≤ c.cut ⊤ := supLE (c.cut_mono le_top) (c.cut_mono le_top)
  unfold pen
  trop only [up,dn,diminish (c.cut U) l,h.marginal j,h.marginal (c.cut_mono (show V ≤ ⊤ from le_top)),
    chain (c.cut U) (c.cut V) (b.cut ⊤),chain (c.cut U) (c.cut V) (d.cut ⊤)]

structure TicketCube (a : B.Label X) (b : I → B.Label X) (c : IPred I → B.Label X) : Prop where
  empty : c emptyP = a
  sq (s) (i : I) : i ∉ s → ∃ p, a.Diamond (b i) (c s) (c (plus i s)) p

@[internal] def eraseSlot (s : IPred I) (i : I) : IPred I := ★(fun k => k ≠ i ∧ s k)
@[internal] def omitSlot (i : I) : IPred I := eraseSlot fullP i

namespace TicketCube
variable {a : B.Label X} {b : I → B.Label X} {c : IPred I → B.Label X}

theorem erase (h : TicketCube a b c) {s : IPred I} {i : I} (g : i ∈ s) :
    ∃ p, a.Diamond (b i) (c (eraseSlot s i)) (c s) p := by
  have t := h.sq (eraseSlot s i) i (by standardize; simp)
  rwa [show plus i (eraseSlot s i) = s by
    standardize with g; ext k; by_cases k = i <;> simp [*]] at t

theorem back (h : TicketCube a b c) (i : I) :
    ∃ p, a.Diamond (b i) (c (omitSlot i)) (c fullP) p :=
  h.erase (mem_fullP i)

theorem other (h : TicketCube a b c) {k i : I} (ne : i ≠ k) :
    (c (omitSlot k)).Arrow (b i) (Hom.id X) := by
  obtain ⟨_,d⟩ := h.erase (s:=omitSlot k) (i:=i) (by standardize with ne; simp [ne])
  exact d.right

variable [G.Small I]

/-- Dry basis cost. -/
theorem total [Nonempty I] (h : TicketCube a b c)
    (sm : G.res (hcard I) ≼ₐ[B.r] 1)
    {U} (u : a.Cheap U)
    (lb : Legal b := by legal) (lc : Legal c := by legal) :
    (a.cut U).m ((c fullP).cut ⊤) =ₐ[B.r] Scale.sum (fun i => a.pen (b i) ⊥ U) := by
  obtain ⟨_,d⟩ := h.back (Classical.arbitrary I)
  have f : (c fullP).Arrow a (Hom.id X) := by simpa using d.top.arrow.comp d.right
  calc
    _ =ₐ[B.r] - (c fullP).d U - - (c emptyP).d U := by
      rw [h.empty]; trop only [delta_cost f U]
    _ =ₐ[B.r] _ := by
      rw [← telescope (fun s => - (c s).d U)]
      focus_sum; intro i
      obtain ⟨_,k⟩ := h.sq _ i (not_past i)
      have t := k.top.pen_cost a.cheap_bot u bot_le
      rw [len_bot,sub_zero] at t
      trop only [k.bot.twist (k.cheap.mp u),t]

/-- Wet basis. -/
theorem decomposition (h : TicketCube a b c)
    (sm : G.res (hcard I) ≼ₐ[B.r] 1)
    {U} (u : a.Cheap U)
    {L} (g : TicketJoin (fun i => (c (omitSlot i)).cut U) L)
    {V : I → X.Sub} (v : ∀ i, a.Cheap (V i))
    {M} (l : (c fullP).cut ⊤ ≤ M)
    (d : ∀ i, (c (omitSlot i)).cut (V i) ≤ M)
    (r : ∀ i, M ≤ a.cut (V i) ⊔ (b i).cut ⊤)
    (lb : Legal b := by legal) (lc : Legal c := by legal) (lv : Legal V := by legal) :
    (L fullP).m M =ₐ[B.r] Scale.sum (fun i => a.pen (b i) (V i) U) := by
  have := g.legal
  calc
    _ =ₐ[B.r] _ := g.chain M sm
    _ =ₐ[B.r] _ := by
      focus_sum; intro i
      obtain ⟨_,k⟩ := h.back i
      refine k.pays u (v i) ((supLE (d i) l).trans sub₂) (supLE (g.high ?_) (r i))
      intro j jx
      have ne : i ≠ j := by rintro rfl; exact not_past _ jx
      exact ((h.other ne).cutLE le_top).trans sub₂

/-- One joint conditional entropy pays all penalties. -/
theorem mask [Nonempty I] (h : TicketCube a b c)
    (sm : G.res (hcard I) ≼ₐ[B.r] 1)
    {U} (u : a.Cheap U)
    {V : I → X.Sub} (v : ∀ i, a.Cheap (V i))
    {K} (f : TicketJoin (fun i => (c (omitSlot i)).cut (V i)) K)
    {L} (g : TicketJoin (fun i => (c (omitSlot i)).cut U) L)
    (lb : Legal b := by legal) (lc : Legal c := by legal) (lv : Legal V := by legal) :
    (a.cut U).m ((c fullP).cut ⊤ ⊔ K fullP) =ₐ[B.r]
      Scale.sum (fun i => a.pen (b i) (V i) U) := by
  have le : L fullP ≤ a.cut U := g.high fun i _ => by
    obtain ⟨_,k⟩ := h.back i
    exact k.left.cutLE le_rfl
  have rev : a.cut U ≤ L fullP ⊔ (c fullP).cut ⊤ := by
    have dry := h.decomposition sm u g (V := fun _ => ⊥) (fun _ => a.cheap_bot) le_rfl
      (fun _ => botCut _ _) (fun i => by
        obtain ⟨_,k⟩ := h.back i
        exact (k.right.cutLE le_rfl).trans sub₂)
    apply le_iff.mpr
    trop only [h.total sm u,dry,Ticket.split le ((c fullP).cut ⊤)]
  let M := (c fullP).cut ⊤ ⊔ K fullP
  change (a.cut U).m M =ₐ[B.r] _
  have rev' : a.cut U ≤ L fullP ⊔ M := rev.trans (lub le_rfl sub₁)
  calc
    _ =ₐ[B.r] (L fullP).m M := by trop only [mono_right le M,charge rev' le_rfl]
    _ =ₐ[B.r] _ := by
      refine h.decomposition sm u g v sub₁ (fun i => (f.low (mem_fullP i)).trans sub₂) ?_
      intro i
      obtain ⟨_,k⟩ := h.back i
      refine supLE ((k.right.cutLE le_rfl).trans sub₂) (f.high ?_)
      intro j _
      by_cases e : i = j
      · subst j; exact (k.left.cutLE le_rfl).trans sub₁
      · exact ((h.other e).cutLE le_top).trans sub₂

end TicketCube

end OAI.NumberTheory.RankCircuits.MW
