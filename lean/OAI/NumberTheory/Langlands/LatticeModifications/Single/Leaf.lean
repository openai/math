module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-!
# Subface leaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open PIT Supply Emission Cuisine Tide Stereo Filter

/-- A narrowing retaining all slots. -/
structure Leaf (F G : Face) : Prop where
  sub : F ⊆ G
  slots : F.slots = G.slots

structure PairLeaf (t u : Twin) : Prop where
  small : t.Good
  large : u.Good
  x : t.x = u.x
  y : t.y = u.y
  fx : t.fx ⊆ u.fx
  fy : t.fy ⊆ u.fy

variable {I : Type} {S : Theme I} {U : UFrame I} {m : S.Records}
  {K : Ac.{0}} [Tensor K] {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
  {F G : Face} {t u : Twin}

lemma PairLeaf.left (L : PairLeaf t u) : Leaf t.fx u.fx :=
  ⟨L.fx, by rw [L.small.left, L.large.left, L.x]⟩

lemma PairLeaf.right (L : PairLeaf t u) : Leaf t.fy u.fy :=
  ⟨L.fy, by rw [L.small.right, L.large.right, L.y]⟩

lemma PairLeaf.whole (L : PairLeaf t u) : Leaf t.face u.face :=
  ⟨Finset.union_subset_union L.fx L.fy, by rw [L.small.slots, L.large.slots, L.x, L.y]⟩

namespace Leaf
variable (L : Leaf F G)
include L

lemma nonempty (h : G.Nonempty) : F.Nonempty := by
  obtain ⟨c,h⟩ := h
  have : c.1 ∈ F.slots := L.slots.symm ▸ Finset.mem_image_of_mem _ h
  obtain ⟨_,h,_⟩ := Finset.mem_image.mp this
  exact ⟨_,h⟩

lemma white {q} (h : F.White q) : G.White q :=
  ⟨h.supports.mono L.sub, h.nonneg, fun _ i => h.positive _ (L.slots.symm ▸ i)⟩

lemma gate {a} (h : (m.station U F).Gate a) : (m.station U G).Gate a :=
  fun hy => h (L.nonempty hy)

lemma near {y q} (h : Near (m.station U F) y q) : Near (m.station U G) y q :=
  ⟨h.supports.mono L.sub, h.current.mono fun _ x => x.mono L.sub, h.le, h.upper⟩

lemma allowed {K A} (h : Allowed U K F A) : Allowed U K G A :=
  h.enlarge (.of_forall fun _ => le_rfl) L.sub

lemma usage {K A r} (h : Usage U K F r A) : Usage U K G r A :=
  { h with toAllowed := L.allowed h.toAllowed }

lemma mark {q A a} (h : Mark (m.station U F) q A a) : Mark (m.station U G) q A a where
  white := L.white h.white
  width := L.near h.width
  allowed := L.allowed h.allowed
  marked := h.marked.mono fun _ h => ⟨h.1,h.2.trans L.slots⟩
  gate := h.gate.mono fun _ => L.gate
  trim := h.trim

lemma for_marker {a : Marker} (h : a.For F) : a.For G :=
  ⟨h.1.trans L.slots, h.2.1, h.2.2.enlarge L.sub⟩

private lemma chip {w k l K A E} (h : Forge.Chip w k K F E l A) : Forge.Chip w k K G E l A :=
  { h with fits := h.fits.enlarge L.sub
           batch := fun b => (h.batch b).imp fun _ g => ⟨g.1,L.for_marker g.2.1,g.2.2⟩ }

private lemma slice {M : Machine I} {p : Forge M} {θ : ℚ →+ PIT.Entry I Idle}
    {E k t q} (h : p.Slice (m.station U F) E k θ t q) :
    p.Slice (m.station U G) E k θ t q := by
  obtain ⟨Y,r,d,qs⟩ := h
  refine ⟨Y, {r with approaches := r.approaches.enlarge L.sub},
    { d with approaches := d.approaches.enlarge L.sub, usage := L.usage d.usage }, ?_⟩
  intro x
  obtain ⟨f,e,b,r⟩ := qs x
  refine ⟨f,e,b.mono ?_,r.mono ?_⟩
  · exact fun _ b => b.mono fun _ _ _ => Exists.imp fun _ q => ⟨L.chip q.1,q.2⟩
  · exact fun _ => Exists.imp fun _ r => ⟨r.1,fun j =>
      (r.2 j).mono fun _ _ q => ⟨L.chip q.1,q.2⟩⟩


lemma sun (h : x.HighSun U p s m G) : x.HighSun U p s m F := by
  intro w sw
  have g := h w (sw.mono L.sub)
  refine ⟨{ g.axis with supports := sw.supports }, ?_⟩
  intro E e k kf t tp q qs
  obtain ⟨Y,r,_,op,f,exec,runs⟩ := g.license E (L.usage e) k kf t tp q (L.slice qs)
  obtain ⟨Y',r',d,-⟩ := qs
  have eq : ∀ᶠ i in U.f, full Y i = full Y' i := by
    filter_upwards [r.gain,r'.gain] with i a b
    simpa [fill,full] using deg_injective ((a ⊤).symm.trans (b ⊤))
  refine ⟨Y, { r with approaches := r'.approaches }, d.usage.toAllowed.mono
    (eq.mono fun _ h => le_of_eq h), ⟨op.1,op.2⟩, f, exec, ?_, ?_, ?_⟩
  · intro x a white
    have ws := L.white white
    have h := runs.raises x a ws
    exact ⟨fun c i => add_eq_zero_iff_eq_neg.mpr (by
      rw [white.supports c i,r'.approaches.supports c i, neg_zero]), h.nonneg,
      fun _ i => h.positive _ (L.slots ▸ i)⟩
  · intro x a z j c A m mark op fit
    exact runs.pay (x := x) (a := a) (L.white z) j c A m (L.mark mark) ⟨op.1,op.2⟩
      ⟨fit.1,fit.2⟩
  · intro x a z A m mark op fit
    exact runs.cube x a (fun v => L.white (z v)) A m (L.mark mark) ⟨op.1,op.2⟩ ⟨fit.1,fit.2⟩

private lemma box {K R A} (h : Supply.Box F K R A) : Supply.Box G K R A :=
  { h with fits := h.fits.enlarge L.sub, supp := h.supp.mono L.sub }

private lemma test {K R A m} (h : TestWord F K R A m) : TestWord G K R A m :=
  ⟨L.box h.toBox,h.marked,h.slots.trans L.slots⟩

private lemma margin {δ A} (h : Margin F δ A) : Margin G δ A := by
  intro s hs
  obtain ⟨k,h,b⟩ := h s (L.slots.symm ▸ hs)
  exact ⟨k,L.sub h,b⟩

lemma positive {N : I → Ac.{0}} [∀ i, Tensor (N i)] {b : ∀ i, Book (N i) Token}
    {K s c v} (h : Positive U K G s b c v) : Positive U K F s b c v := by
  refine ⟨h.continuous, fun R ε δ e d => ?_⟩
  obtain ⟨_,p,r,ae⟩ := h.checks R ε δ e d
  refine ⟨_,p, r, ae.mono fun _ x => ?_⟩
  exact
   { rank := fun a => x.rank (L.test a)
     insert := fun a b => x.insert (L.test a) (L.box b)
     trim := fun a b d e m => x.trim (L.test a) (L.test b) d e (L.margin m)
     ratio := fun a n => x.ratio (L.test a) (n.mono L.sub)
     bank := fun a c p d n j f b l t w => x.bank (L.box a) (L.test c) p d (n.mono L.sub)
       j f b l t (w.imp_right fun e => ⟨e.1,L.margin e.2⟩) }

lemma age {d} (h : x.Age U p s d G m) : x.Age U p s d F m where
  toEquipped := h.toEquipped
  nonempty := L.nonempty h.nonempty
  decks := { h.decks with covers := fun a ha => L.sub.trans (h.decks.covers a ha) }
  sound := h.sound
  bright := h.bright.imp fun _ => L.positive
  sun := L.sun h.sun

lemma fluid (h : Fluid x U m G) : Fluid x U m F :=
  h.imp fun _ e => ⟨L.positive e.1,fun w c => e.2 w (L.white c)⟩

lemma primed (h : Primed U p s G m) : Primed U p s F m :=
  ⟨h.age.imp fun _ => L.age, L.fluid h.fluid, h.wide, h.onTokens⟩

end Leaf

lemma PairLeaf.ready (L : PairLeaf t u) (h : Ready U p s u m) : Ready U p s t m where
  good := L.small
  age := h.age.imp fun _ a => ⟨L.left.age a.1,L.right.age a.2.1,L.whole.age a.2.2⟩
  left := L.left.fluid h.left
  right := L.right.fluid h.right
  fluid := L.whole.fluid h.fluid
  wide := h.wide
  onTokens := h.onTokens
  split := h.split

variable {M : Machine I}

namespace Leaf
variable (L : Leaf F G)
include L

lemma shoal {q} {a : Batch M.N} (h : Shoal (m.station U F) q a) :
    Shoal (m.station U G) q a :=
  ⟨h.width.imp fun _ p => ⟨L.near p.1,p.2⟩, L.allowed h.allowed, h.spare⟩

lemma swarm {q} {a : Batch M.N} (h : Swarm (m.station U F) q a) :
    Swarm (m.station U G) q a := by
  refine ⟨L.shoal h.toShoal, L.white h.white, h.markers.imp fun _ b =>
    b.mono fun _ => Exists.imp fun _ p => ⟨?_,p.2⟩⟩
  intro j
  obtain ⟨h,s,g⟩ := p.1 j
  exact ⟨h,s.trans L.slots,L.gate g⟩

lemma swell {q a w d c} (h : Swell M (m.station U F) q a w d c) :
    Swell M (m.station U G) q a w d c where
  marked := {
    approaches := h.marked.approaches.enlarge L.sub
    allowed := L.allowed h.marked.allowed
    term := h.marked.term
    regular := ⟨h.marked.regular.1,h.marked.regular.2⟩
    badge := h.marked.badge.mono fun _ p => ⟨p.1,L.for_marker p.2.1,L.gate p.2.2⟩
    mass := h.marked.mass }
  white := L.white h.white
  mass := h.mass

end Leaf

end OAI.NumberTheory.Langlands.LatticeModifications.Single
